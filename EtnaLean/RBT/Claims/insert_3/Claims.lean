import EtnaLean.RBT.Claims.insert_3.Pred
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/insert_3: bug soundness, fix correctness, and fix soundness

S = `insert x.k x.v x.t`. In `Sb_insert_3.ins`, the equality branch (`x = y`) returns
`T rb a y vy b` instead of `T rb a y vx b`, keeping the old value `vy`.

The blind predicate b = `member` says some node of `x.t` has key `x.k` and a value different
from `x.v` (`hasKeyWithDifferentValue x.k x.v x.t`).

All three claims are proved as stated:
- **BS**: on a BST satisfying b, `Sb_insert_3.ins` preserves `toList`, so `toList (Sb.insert k v t)
  = toList t`, which still contains `(k, w)` with `w ≠ v` and therefore cannot equal
  `L_insert (k, v) (deleteKey k (toList t))`; hence `prop_InsertModel` fails (`some false`).
  Uses only `SpecLib` / `Lib.Tree` / `Lib.AList` lemmas (no `RBT.Lib.Sf` theorems).
- **FS**: off b, every node with key `k` already holds `v`, so `Sb_insert_3.ins` and `Sf.ins`
  (and hence `Sb_insert_3.insert` and `Sf.insert`) return the exact same tree. Needs neither
  `Valid` nor any library theorems.
- **FC**: follows directly from `SpecSf.prop_InsertPost_valid` and `SpecSf.prop_InsertModel_valid`.
- **Exact footprint** (bonus): `Valid x → member x = true → Sb x ≠ Sf x`, so `r = ¬b` is an
  exact footprint of the fix.
-/

namespace RBT.Claims.insert_3
open RBT Color Tree RBT.SpecLib Etna

/-! ## Bug soundness -/

theorem toList_Sb_blacken (t : Tree) : toList (Sb_insert_3.blacken t) = toList t := by
  cases t <;> rfl

theorem toList_Sb_balance (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    toList (Sb_insert_3.balance c l k v r) = toList l ++ [(k, v)] ++ toList r := by
  unfold Sb_insert_3.balance
  split <;> simp [toList, List.append_assoc]

/-- `hasKeyWithDifferentValue k v t = true` witnesses a binding `(k, w)` in `toList t` with `w ≠ v`. -/
theorem exists_mem_toList_of_hasKeyWithDifferentValue {k v : Int} {t : Tree}
    (h : hasKeyWithDifferentValue k v t = true) : ∃ w, (k, w) ∈ toList t ∧ w ≠ v := by
  induction t with
  | E => simp [hasKeyWithDifferentValue] at h
  | T c l y vy r ihl ihr =>
    simp only [hasKeyWithDifferentValue, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨rfl, hne⟩ | hl) | hr
    · exact ⟨vy, by simp [toList], hne⟩
    · obtain ⟨w, hw, hne⟩ := ihl hl
      exact ⟨w, by simp [toList, hw], hne⟩
    · obtain ⟨w, hw, hne⟩ := ihr hr
      exact ⟨w, by simp [toList, hw], hne⟩

/-- On a BST satisfying b, the buggy `ins` preserves the in-order bindings `toList`. -/
theorem toList_Sb_ins_of_hasKeyWithDifferentValue {k v : Int} {t : Tree}
    (hbst : isBST t = true) (h : hasKeyWithDifferentValue k v t = true) :
    toList (Sb_insert_3.ins k v t) = toList t := by
  induction t with
  | E => simp [hasKeyWithDifferentValue] at h
  | T c l y vy r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff c l y vy r).mp hbst
    simp only [hasKeyWithDifferentValue, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Sb_insert_3.ins]
    rcases h with (⟨rfl, _⟩ | hbl) | hbr
    · simp
    · obtain ⟨w, hw, _⟩ := exists_mem_toList_of_hasKeyWithDifferentValue hbl
      have hlt : k < y := hlk (k, w) hw
      simp [hlt, toList_Sb_balance, ihl hl hbl, toList]
    · obtain ⟨w, hw, _⟩ := exists_mem_toList_of_hasKeyWithDifferentValue hbr
      have hgt : y < k := hrk (k, w) hw
      have hnlt : ¬ k < y := by omega
      simp [hnlt, hgt, toList_Sb_balance, ihr hr hbr, toList]

/-- On b, `prop_InsertModel` fails on the buggy code (`some false`). -/
theorem prop_InsertModel_fails {x : Input} (hv : Valid x) (hm : member x = true) :
    SpecSb_insert_3.prop_InsertModel x.t x.k x.v = some false := by
  have hbst : isBST x.t = true := ((isRBT_iff x.t).mp hv).1
  obtain ⟨w, hw, hne⟩ := exists_mem_toList_of_hasKeyWithDifferentValue hm
  have hlist : toList (Sb_insert_3.insert x.k x.v x.t) = toList x.t := by
    rw [Sb_insert_3.insert, toList_Sb_blacken, toList_Sb_ins_of_hasKeyWithDifferentValue hbst hm]
  have hne_list : toList x.t ≠ L_insert (x.k, x.v) (deleteKey x.k (toList x.t)) := by
    intro heq
    have hmem : (x.k, w) ∈ L_insert (x.k, x.v) (deleteKey x.k (toList x.t)) := heq ▸ hw
    rcases mem_L_insert hmem with hpair | hdel
    · exact hne (Prod.mk.inj hpair).2
    · exact (mem_deleteKey.mp hdel).2 rfl
  simp [SpecSb_insert_3.prop_InsertModel, implies, show isRBT x.t = true from hv, hlist, eqb,
    hne_list]

/-- **Bug soundness (PROVED).** Every valid input in b violates P on the buggy code. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x :=
  fun hP => hP.2 (prop_InsertModel_fails hv hm)

/-! ## Fix soundness -/

theorem Sb_blacken_eq_Sf_blacken (t : Tree) : Sb_insert_3.blacken t = Sf.blacken t := by
  cases t <;> rfl

theorem Sb_balance_eq_Sf_balance (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    Sb_insert_3.balance c l k v r = Sf.balance c l k v r := rfl

/-- Off b, the buggy and the fixed `ins` return the exact same tree (no invariant needed). -/
theorem Sb_ins_eq_Sf_ins {k v : Int} {t : Tree} (h : hasKeyWithDifferentValue k v t = false) :
    Sb_insert_3.ins k v t = Sf.ins k v t := by
  induction t with
  | E => rfl
  | T c l y vy r ihl ihr =>
    simp only [hasKeyWithDifferentValue, Bool.or_eq_false_iff, Bool.and_eq_false_imp,
      decide_eq_true_eq, decide_eq_false_iff_not, Decidable.not_not] at h
    obtain ⟨⟨hnode, hl⟩, hr⟩ := h
    simp only [Sb_insert_3.ins, Sf.ins, Sb_balance_eq_Sf_balance, ihl hl, ihr hr]
    by_cases hlt : k < y
    · simp [hlt]
    · by_cases hgt : y < k
      · simp [hlt, hgt]
      · simp [hlt, hgt, hnode (by omega)]

/-- **Fix soundness (PROVED).** On every valid input outside b, the fix changes nothing:
the buggy and the fixed `insert` return the same tree. (`Valid` is not needed.) -/
theorem fix_soundness (x : Input) (_hv : Valid x) (hm : member x = false) :
    Sb_insert_3.insert x.k x.v x.t = Sf.insert x.k x.v x.t := by
  rw [Sb_insert_3.insert, Sf.insert, Sb_blacken_eq_Sf_blacken, Sb_ins_eq_Sf_ins hm]

/-! ## Fix correctness -/

/-- **Fix correctness (PROVED).** The correct code satisfies P on every valid input in b
(in fact on every valid input). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true) : Pf x :=
  ⟨fun k2 => by simp [Holds, SpecSf.prop_InsertPost_valid hv],
   by simp [Holds, SpecSf.prop_InsertModel_valid hv]⟩

/-! ## Exact footprint -/

/-- Together with `fix_soundness`, `r = ¬b` is an exact footprint of the fix: on every valid
input in b, the buggy and fixed `insert` return different trees. -/
theorem fix_changes_output (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_insert_3.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t := by
  intro heq
  have hb := prop_InsertModel_fails hv hm
  have hf := SpecSf.prop_InsertModel_valid hv x.k x.v
  simp only [SpecSb_insert_3.prop_InsertModel, SpecSf.prop_InsertModel, heq] at hb hf
  rw [hb] at hf
  simp at hf

end RBT.Claims.insert_3
