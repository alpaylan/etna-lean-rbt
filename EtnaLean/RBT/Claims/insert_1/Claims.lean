import EtnaLean.RBT.Claims.insert_1.Pred
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/insert_1: bug soundness, fix correctness, and fix soundness

S = `insert x.k x.v x.t`. The mutant `Sb_insert_1.ins` discards the input tree in its `T` branch
and always returns `T R E k v E`, so `Sb_insert_1.insert` always returns the singleton
`T B E k v E` and loses every other binding. b = `member`: the tree holds a key other than `k`.

All three claims are proved as stated. Neither BS nor FS uses `RBT.Lib.Sf` correctness theorems
(BS uses only `SpecLib` / `Lib.AList`; FS uses only `Lib.Tree`). Fix soundness needs `Valid`: on
the non-BST `T B (T B E 0 1 E) 0 2 E` with `k = 0` (every key is `0`, so b is false), the two
codes differ.
-/

namespace RBT.Claims.insert_1
open RBT Color Tree RBT.SpecLib Etna

/-! ## The buggy code -/

/-- The mutant's insert always returns the singleton black node at `(k, v)`. -/
theorem sb_insert_eq (k v : Int) (t : Tree) : Sb_insert_1.insert k v t = T B E k v E := by
  cases t <;> rfl

/-! ## The predicate b -/

theorem hasOtherKey_eq_true_iff (k : Int) (t : Tree) :
    hasOtherKey k t = true ↔ ∃ p ∈ toList t, p.1 ≠ k := by
  induction t with
  | E => simp [hasOtherKey, toList]
  | T c l y vy r ihl ihr =>
    simp only [hasOtherKey, Bool.or_eq_true, decide_eq_true_eq, ihl, ihr, toList,
      List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons]
    constructor
    · rintro ((hne | ⟨p, hp, hne⟩) | ⟨p, hp, hne⟩)
      · exact ⟨(y, vy), Or.inr (Or.inl rfl), hne⟩
      · exact ⟨p, Or.inl hp, hne⟩
      · exact ⟨p, Or.inr (Or.inr hp), hne⟩
    · rintro ⟨p, hp | rfl | hp, hne⟩
      · exact Or.inl (Or.inr ⟨p, hp, hne⟩)
      · exact Or.inl (Or.inl hne)
      · exact Or.inr ⟨p, hp, hne⟩

theorem member_eq_true_iff (x : Input) :
    member x = true ↔ ∃ p ∈ toList x.t, p.1 ≠ x.k :=
  hasOtherKey_eq_true_iff x.k x.t

theorem member_eq_false_iff (x : Input) :
    member x = false ↔ ∀ p ∈ toList x.t, p.1 = x.k := by
  rw [Bool.eq_false_iff, ne_eq, member_eq_true_iff]
  simp

/-- A BST whose keys are all `k` is empty or a single node at `k`. -/
theorem eq_E_or_single_of_keys_eq {t : Tree} {k : Int} (hv : isBST t = true)
    (h : ∀ p ∈ toList t, p.1 = k) : t = E ∨ ∃ c v', t = T c E k v' E := by
  cases t with
  | E => exact Or.inl rfl
  | T c l y vy r =>
    obtain ⟨_, _, hlk, hrk⟩ := (isBST_T_iff c l y vy r).mp hv
    have hy : y = k := h (y, vy) (by simp [toList])
    have hl : l = E := by
      cases l with
      | E => rfl
      | T _ _ kl vl _ =>
        have h1 := hlk (kl, vl) (by simp [toList])
        have h2 := h (kl, vl) (by simp [toList])
        omega
    have hr : r = E := by
      cases r with
      | E => rfl
      | T _ _ kr vr _ =>
        have h1 := hrk (kr, vr) (by simp [toList])
        have h2 := h (kr, vr) (by simp [toList])
        omega
    exact Or.inr ⟨c, vy, by rw [hl, hr, hy]⟩

/-! ## Bug soundness -/

/-- When `x.t` contains a key `k2 ≠ x.k`, `prop_InsertModel` fails on `Sb_insert_1`: the buggy
output's list `[(x.k, x.v)]` drops `k2`, while `L_insert (x.k, x.v) (deleteKey x.k (toList x.t))`
retains it. -/
theorem sb_prop_InsertModel_fails {x : Input} (hv : Valid x) (hm : member x = true) :
    SpecSb_insert_1.prop_InsertModel x.t x.k x.v = some false := by
  obtain ⟨⟨k2, v2⟩, hmem, hne⟩ := (member_eq_true_iff x).mp hm
  have hne' : x.k ≠ k2 := fun h => hne h.symm
  have hneq : toList (Sb_insert_1.insert x.k x.v x.t) ≠
      L_insert (x.k, x.v) (deleteKey x.k (toList x.t)) := by
    intro heq
    have hfind := congrArg (L_find k2) heq
    rw [sb_insert_eq, toList_T, toList_E, List.nil_append, List.append_nil, L_find_cons,
      L_find_nil, L_find_L_insert, L_find_deleteKey] at hfind
    simp only [hne', ite_false] at hfind
    have hsome := L_find_isSome_of_mem hmem
    rw [← hfind] at hsome
    simp at hsome
  simp [SpecSb_insert_1.prop_InsertModel, implies, show isRBT x.t = true from hv, eqb, hneq]

/-- **BS**: on a valid RBT that holds a key other than `k`, P fails on the buggy code. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x :=
  fun ⟨_, hmodel⟩ => hmodel (sb_prop_InsertModel_fails hv hm)

/-! ## Fix correctness -/

/-- **FC**: P holds on the correct code at every valid input (b is not needed). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true) : Pf x :=
  ⟨fun k2 => by simp [Holds, SpecSf.prop_InsertPost_valid hv],
   by simp [Holds, SpecSf.prop_InsertModel_valid hv]⟩

/-! ## Fix soundness -/

/-- **FS**: on a valid RBT with no key other than `k`, the buggy and correct insert agree. -/
theorem fix_soundness (x : Input) (hv : Valid x) (hm : member x = false) :
    Sb_insert_1.insert x.k x.v x.t = Sf.insert x.k x.v x.t := by
  have hbst : isBST x.t = true := ((isRBT_iff x.t).mp hv).1
  rcases eq_E_or_single_of_keys_eq hbst ((member_eq_false_iff x).mp hm) with h | ⟨c, v', h⟩
  · rw [h]; rfl
  · rw [h, sb_insert_eq]; simp [Sf.insert, Sf.ins, Sf.blacken]

/-- Extra: on every valid RBT where b holds, the outputs differ (so `r = ¬b` is an exact
footprint of the fix). -/
theorem fix_changes_output (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_insert_1.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t := by
  intro heq
  have hb := sb_prop_InsertModel_fails hv hm
  have hf := SpecSf.prop_InsertModel_valid hv x.k x.v
  simp only [SpecSb_insert_1.prop_InsertModel, SpecSf.prop_InsertModel, heq] at hb hf
  rw [hb] at hf
  simp at hf

end RBT.Claims.insert_1
