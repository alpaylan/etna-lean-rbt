import EtnaLean.RBT.Claims.insert_2.Pred
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/insert_2: bug soundness, fix correctness, and fix soundness

The mutant drops the right-descent branch of `ins`: whenever `¬ (x < y)`, it stops and returns
`T rb a y vx b`, so it descends only along the left spine and overwrites the value of the first
left-spine node `(y, vy)` with `y ≤ x` (when `y < x`, this is `rightTurnNode t x`). Because
`balance` and `blacken` preserve `toList`, `Sb_insert_2.insert` leaves every binding unchanged
except that `y` is rebound to `v` and `k` is not inserted.

* BS `bug_soundness`: on a valid member, `InsertModel` fails (at key `y` when `vy ≠ v`, or at
  key `k` when `(k, v) ∉ toList t`). Uses only `SpecLib`, `Lib/AList`, and `Lib/Tree` (no `Sf`
  correctness theorems).
* FC `fix_correctness`: from `RBT.SpecSf.prop_InsertPost_valid` and `prop_InsertModel_valid`.
* FS `fix_soundness`: on a valid non-member, the buggy and correct outputs are equal (uses
  `isBST` and `noRedRed`, so `Sf.ins` on an existing binding leaves `r` unchanged and `balance`
  is the identity). Uses no `Sf` correctness theorems.
* `footprint_exact`: on a valid member the outputs differ, so `¬ member` is the exact footprint.
-/

namespace RBT.Claims.insert_2
open RBT Color Tree RBT.SpecLib Etna

/-! ## Unchanged helpers of `Sb_insert_2` -/

theorem toList_sb_blacken (t : Tree) : toList (Sb_insert_2.blacken t) = toList t := by
  cases t <;> rfl

theorem toList_sb_balance (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    toList (Sb_insert_2.balance c l k v r) = toList l ++ [(k, v)] ++ toList r := by
  unfold Sb_insert_2.balance
  split <;> simp [toList, List.append_assoc]

theorem sb_blacken_eq_sf_blacken (t : Tree) : Sb_insert_2.blacken t = Sf.blacken t := by
  cases t <;> rfl

theorem sb_balance_eq_sf_balance (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    Sb_insert_2.balance c l k v r = Sf.balance c l k v r := by
  unfold Sb_insert_2.balance Sf.balance
  split <;> grind

/-! ## The blind predicate, unfolded -/

theorem rightTurnNode_E (k : Int) : rightTurnNode E k = none := rfl

/-- `rightTurnNode` descends left while `k < k'`, returns `some (k', v')` when `k' < k`, and
returns `none` when `k = k'`. -/
theorem rightTurnNode_T (c : Color) (l : Tree) (k' v' : Int) (r : Tree) (k : Int) :
    rightTurnNode (T c l k' v' r) k =
      if k < k' then rightTurnNode l k
      else if k' < k then some (k', v')
      else none := by
  by_cases hlt : k < k'
  · have hle : ¬ (k' ≤ k) := by omega
    simp [rightTurnNode, leftSpine, hlt, hle]
  · have hle : k' ≤ k := by omega
    simp [rightTurnNode, leftSpine, hlt, hle]

theorem member_eq_true_iff (x : Input) :
    member x = true ↔
      ∃ y vy, rightTurnNode x.t x.k = some (y, vy) ∧
        (vy ≠ x.v ∨ (x.k, x.v) ∉ toList x.t) := by
  unfold member hasBinding
  cases rightTurnNode x.t x.k with
  | none => simp
  | some p =>
    obtain ⟨y, vy⟩ := p
    simp [Bool.or_eq_true]
    grind

theorem member_eq_false_iff (x : Input) :
    member x = false ↔
      ∀ y vy, rightTurnNode x.t x.k = some (y, vy) →
        vy = x.v ∧ (x.k, x.v) ∈ toList x.t := by
  unfold member hasBinding
  cases rightTurnNode x.t x.k with
  | none => simp
  | some p =>
    obtain ⟨y, vy⟩ := p
    simp [Bool.or_eq_false_iff]

/-! ## Bug soundness (BS) -/

/-- When `rightTurnNode t k = some (y, vy)` on a BST, `y < k`, `toList t` looks up `y` to `vy`,
and `Sb_insert_2.ins k v t` changes only `y`'s lookup in `toList` (to `v`). -/
theorem L_find_sb_ins_of_rightTurnNode {t : Tree} {k v y vy : Int}
    (hb : isBST t = true) (hr : rightTurnNode t k = some (y, vy)) :
    y < k ∧ L_find y (toList t) = some vy ∧
      ∀ k2, L_find k2 (toList (Sb_insert_2.ins k v t)) =
        if y = k2 then some v else L_find k2 (toList t) := by
  induction t with
  | E => simp [rightTurnNode_E] at hr
  | T c l k' v' r ihl _ =>
    obtain ⟨hl, _, hlk, _⟩ := (isBST_T_iff c l k' v' r).mp hb
    rw [rightTurnNode_T] at hr
    by_cases hlt : k < k'
    · simp only [hlt, ite_true] at hr
      obtain ⟨hyk, hfy, hfl⟩ := ihl hl hr
      refine ⟨hyk, ?_, ?_⟩
      · simp [toList, List.append_assoc, L_find_append, hfy]
      · intro k2
        simp only [Sb_insert_2.ins, hlt, ite_true, toList_sb_balance, toList,
          List.append_assoc, List.singleton_append, L_find_append, hfl k2]
        split <;> rfl
    · simp only [hlt, ite_false] at hr
      split at hr
      · next hgt =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hnone : L_find k' (toList l) = none :=
          L_find_eq_none (fun p hp => by have := hlk p hp; omega)
        refine ⟨hgt, ?_, ?_⟩
        · simp [toList, List.append_assoc, L_find_append, L_find_cons, hnone]
        · intro k2
          simp only [Sb_insert_2.ins, hlt, ite_false, toList, List.append_assoc,
            List.singleton_append, L_find_append, L_find_cons]
          by_cases hk2 : k' = k2
          · subst hk2; simp [hnone]
          · simp [hk2]
      · simp at hr

/-- On a valid member, `InsertModel` fails on `Sb_insert_2`. -/
theorem not_insertModel_of_member (x : Input) (hv : Valid x) (hb : member x = true) :
    ¬ Holds (SpecSb_insert_2.prop_InsertModel x.t x.k x.v) := by
  intro hm
  have hbst : isBST x.t = true := ((isRBT_iff x.t).mp hv).1
  have heq : toList (Sb_insert_2.insert x.k x.v x.t) =
      L_insert (x.k, x.v) (deleteKey x.k (toList x.t)) := by
    have hv' : isRBT x.t = true := hv
    simpa [SpecSb_insert_2.prop_InsertModel, implies, hv', Holds, eqb] using hm
  obtain ⟨y, vy, hrt, hcase⟩ := (member_eq_true_iff x).mp hb
  obtain ⟨hyk, hfy, hfl⟩ := L_find_sb_ins_of_rightTurnNode (v := x.v) hbst hrt
  have hL : ∀ k2, L_find k2 (toList (Sb_insert_2.ins x.k x.v x.t)) =
      if x.k = k2 then some x.v else L_find k2 (toList x.t) := by
    intro k2
    have h := congrArg (L_find k2) heq
    simp only [Sb_insert_2.insert, toList_sb_blacken, L_find_L_insert, L_find_deleteKey] at h
    by_cases hk : x.k = k2 <;> simpa [hk] using h
  rcases hcase with hvy | hmem
  · have h := hL y
    rw [hfl y] at h
    simp only [ite_true, show x.k ≠ y by omega, ite_false, hfy, Option.some.injEq] at h
    exact hvy h.symm
  · have h := hL x.k
    rw [hfl x.k] at h
    simp only [show y ≠ x.k by omega, ite_false, ite_true] at h
    exact hmem (mem_of_L_find_eq_some h)

/-- **Bug soundness (PROVED).** On a valid input in b, the buggy insert violates P
(`InsertModel` fails). -/
theorem bug_soundness (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x :=
  fun ⟨_, hm⟩ => not_insertModel_of_member x hv hb hm

/-! ## Fix correctness (FC) -/

/-- **Fix correctness (PROVED).** On a valid input in b, the correct insert satisfies P
(as on every valid input). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hb : member x = true) : Pf x :=
  ⟨fun k2 => by simp [Holds, SpecSf.prop_InsertPost_valid hv x.k k2 x.v],
   by simp [Holds, SpecSf.prop_InsertModel_valid hv x.k x.v]⟩

/-! ## Fix soundness (FS) and exact footprint -/

/-- `Sf.balance` is a no-op when both subtrees have no red-red violations. -/
theorem sf_balance_eq_T_of_noRedRed {c : Color} {l : Tree} {k v : Int} {r : Tree}
    (hl : noRedRed l = true) (hr : noRedRed r = true) :
    Sf.balance c l k v r = T c l k v r := by
  unfold Sf.balance
  split
  · simp [noRedRed, blackRoot] at hl
  · simp [noRedRed, blackRoot] at hl
  · simp [noRedRed, blackRoot] at hr
  · simp [noRedRed, blackRoot] at hr
  · rfl

/-- On a BST with no red-red violations, re-inserting an existing binding leaves the tree
unchanged. -/
theorem sf_ins_of_mem_toList {k v : Int} {t : Tree}
    (hb : isBST t = true) (hc : noRedRed t = true) (hmem : (k, v) ∈ toList t) :
    Sf.ins k v t = t := by
  induction t with
  | E => simp [toList] at hmem
  | T c l k' v' r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff c l k' v' r).mp hb
    obtain ⟨cl, cr, _⟩ := (noRedRed_T_iff c l k' v' r).mp hc
    simp only [toList, List.append_assoc, List.singleton_append, List.mem_append,
      List.mem_cons, Prod.mk.injEq] at hmem
    simp only [Sf.ins]
    by_cases hlt : k < k'
    · have hml : (k, v) ∈ toList l := by
        rcases hmem with h | ⟨rfl, rfl⟩ | h
        · exact h
        · omega
        · have := hrk (k, v) h; simp at this; omega
      simp only [hlt, ite_true, ihl hl cl hml, sf_balance_eq_T_of_noRedRed cl cr]
    · by_cases hgt : k' < k
      · have hmr : (k, v) ∈ toList r := by
          rcases hmem with h | ⟨rfl, rfl⟩ | h
          · have := hlk (k, v) h; simp at this; omega
          · omega
          · exact h
        simp only [hlt, hgt, ite_false, ite_true, ihr hr cr hmr, sf_balance_eq_T_of_noRedRed cl cr]
      · have hveq : v = v' := by
          rcases hmem with h | ⟨_, rfl⟩ | h
          · have := hlk (k, v) h; simp at this; omega
          · rfl
          · have := hrk (k, v) h; simp at this; omega
        simp [hlt, hgt, hveq]

/-- On a BST without red-red violations, `Sb_insert_2.ins` equals `Sf.ins` whenever any
right-turn node on the left spine is masked (`vy = v` and `(k, v) ∈ toList t`). -/
theorem sb_ins_eq_sf_ins {k v : Int} {t : Tree}
    (hb : isBST t = true) (hc : noRedRed t = true)
    (h : ∀ y vy, rightTurnNode t k = some (y, vy) → vy = v ∧ (k, v) ∈ toList t) :
    Sb_insert_2.ins k v t = Sf.ins k v t := by
  induction t with
  | E => rfl
  | T c l k' v' r ihl _ =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff c l k' v' r).mp hb
    obtain ⟨cl, cr, _⟩ := (noRedRed_T_iff c l k' v' r).mp hc
    by_cases hlt : k < k'
    · have hl' : ∀ y vy, rightTurnNode l k = some (y, vy) → vy = v ∧ (k, v) ∈ toList l := by
        intro y vy hrt
        have ⟨hvy, hmem⟩ := h y vy (by rw [rightTurnNode_T]; simp [hlt, hrt])
        refine ⟨hvy, ?_⟩
        simp only [toList, List.append_assoc, List.singleton_append, List.mem_append,
          List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with hm | ⟨rfl, rfl⟩ | hm
        · exact hm
        · omega
        · have := hrk (k, v) hm; simp at this; omega
      simp only [Sb_insert_2.ins, Sf.ins, hlt, ite_true, sb_balance_eq_sf_balance, ihl hl cl hl']
    · by_cases hgt : k' < k
      · have ⟨hvy, hmem⟩ := h k' v' (by rw [rightTurnNode_T]; simp [hlt, hgt])
        have hmr : (k, v) ∈ toList r := by
          simp only [toList, List.append_assoc, List.singleton_append, List.mem_append,
            List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with hm | ⟨rfl, rfl⟩ | hm
          · have := hlk (k, v) hm; simp at this; omega
          · omega
          · exact hm
        subst hvy
        simp only [Sb_insert_2.ins, Sf.ins, hlt, hgt, ite_false, ite_true,
          sf_ins_of_mem_toList hr cr hmr, sf_balance_eq_T_of_noRedRed cl cr]
      · simp [Sb_insert_2.ins, Sf.ins, hlt, hgt]

/-- **Fix soundness (PROVED).** On a valid input outside b, the buggy and correct inserts return
the exact same tree. -/
theorem fix_soundness (x : Input) (hv : Valid x) (hb : member x = false) :
    Sb_insert_2.insert x.k x.v x.t = Sf.insert x.k x.v x.t := by
  obtain ⟨hbst, _, hnr⟩ := (isRBT_iff x.t).mp hv
  simp only [Sb_insert_2.insert, Sf.insert, sb_blacken_eq_sf_blacken]
  exact congrArg Sf.blacken (sb_ins_eq_sf_ins hbst hnr ((member_eq_false_iff x).mp hb))

/-- **Exact footprint.** On a valid input in b, the buggy and correct inserts differ. With
`fix_soundness`, `¬ member` is the exact footprint of the fix on valid inputs. -/
theorem footprint_exact (x : Input) (hv : Valid x) (hb : member x = true) :
    Sb_insert_2.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t := by
  intro heq
  have hsf := (fix_correctness x hv hb).2
  apply not_insertModel_of_member x hv hb
  simpa only [SpecSb_insert_2.prop_InsertModel, SpecSf.prop_InsertModel, heq] using hsf

end RBT.Claims.insert_2
