import EtnaLean.RBT.Lib.Tree
import EtnaLean.RBT.Variants.SpecSf
/-!
# The correct RBT code `Sf` against the specification

For the correct code (`Variants/Sf.lean`): `find` equals `L_find` on `toList`; `insert` preserves
`isRBT`, `find`, and the list model `L_insert ∘ deleteKey`; and `delete` (under the fuel bound
`2 * size t < fuel`) returns `some t'` preserving `isRBT`, `find`, and the list model `deleteKey`.
The final section proves the direct properties of `Variants/SpecSf.lean` on valid inputs.

Proof guide: `rocq-etna/rbt/RbtLib.v` and `RbtSf.v` (Okasaki insert; Kahrs delete).
-/

namespace RBT.Sf
open RBT Color Tree RBT.SpecLib

/-! ## `find` -/

/-- On a BST, `find` is the lookup in the in-order bindings. -/
theorem find_eq_L_find (k : Int) {t : Tree} (h : isBST t = true) :
    find k t = L_find k (toList t) := by
  induction t with
  | E => rfl
  | T c l k' v r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff c l k' v r).mp h
    simp only [find, toList, List.append_assoc, List.singleton_append, L_find_append, L_find_cons]
    by_cases hlt : k < k'
    · have hnone : L_find k (toList r) = none :=
        L_find_eq_none (fun p hp => by have := hrk p hp; omega)
      simp [hlt, ihl hl, hnone, Int.ne_of_gt hlt]
    · have hnone : L_find k (toList l) = none :=
        L_find_eq_none (fun p hp => by have := hlk p hp; omega)
      by_cases hgt : k' < k
      · simp [hlt, hgt, ihr hr, hnone, Int.ne_of_lt hgt]
      · have hk : k' = k := by omega
        simp [hnone, hk]

/-- Two BSTs with the same in-order bindings agree on `find`. -/
theorem find_eq_of_toList_eq {t u : Tree} (ht : isBST t = true) (h : toList t = toList u)
    (k : Int) : find k t = find k u := by
  have hu : isBST u = true := (isBST_of_toList_eq h).mp ht
  rw [find_eq_L_find k ht, find_eq_L_find k hu, h]

/-- `find` is `none` for keys absent from `toList` (no invariant needed). -/
theorem find_eq_none_of_not_mem_toList {k : Int} {t : Tree} (h : ∀ p ∈ toList t, p.1 ≠ k) :
    find k t = none := by
  induction t with
  | E => rfl
  | T c l k' v r ihl ihr =>
    simp only [toList, List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at h
    simp only [find]
    split
    · exact ihl (fun p hp => h p (Or.inl hp))
    · split
      · exact ihr (fun p hp => h p (Or.inr (Or.inr hp)))
      · exfalso
        exact h (k', v) (Or.inr (Or.inl rfl)) (by omega)

/-! ## `blacken` -/

theorem toList_blacken (t : Tree) : toList (blacken t) = toList t := by
  cases t <;> rfl

theorem find_blacken (k : Int) (t : Tree) : find k (blacken t) = find k t := by
  cases t <;> rfl

theorem isBST_blacken (t : Tree) : isBST (blacken t) = isBST t := by
  cases t <;> rfl

theorem consistentBlackHeight_blacken {t : Tree} (h : consistentBlackHeight t = true) :
    consistentBlackHeight (blacken t) = true := by
  cases t with
  | E => exact h
  | T c l k v r =>
    simp only [blacken, consistentBlackHeight_T_iff] at h ⊢
    exact h

theorem noRedRed_blacken {t : Tree} (h : noRedRedChildren t = true) :
    noRedRed (blacken t) = true := by
  cases t with
  | E => rfl
  | T c l k v r => simpa [blacken, noRedRedChildren, noRedRed] using h

/-! ## `balance` -/

theorem toList_balance (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    toList (balance c l k v r) = toList l ++ [(k, v)] ++ toList r := by
  unfold balance
  split <;> simp [toList, List.append_assoc]

theorem toList_balance_eq_T (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    toList (balance c l k v r) = toList (T c l k v r) :=
  toList_balance c l k v r

theorem isBST_balance {c : Color} {l : Tree} {k v : Int} {r : Tree}
    (h : isBST (T c l k v r) = true) : isBST (balance c l k v r) = true :=
  (isBST_of_toList_eq (toList_balance_eq_T c l k v r)).mpr h

theorem find_balance {c : Color} {l : Tree} {k v : Int} {r : Tree}
    (h : isBST (T c l k v r) = true) (k2 : Int) :
    find k2 (balance c l k v r) = find k2 (T c l k v r) :=
  (find_eq_of_toList_eq h (toList_balance_eq_T c l k v r).symm k2).symm

theorem consistentBlackHeight_balance {c : Color} {l : Tree} {k v : Int} {r : Tree}
    (hl : consistentBlackHeight l = true) (hr : consistentBlackHeight r = true)
    (hb : bh l = bh r) :
    consistentBlackHeight (balance c l k v r) = true ∧
      bh (balance c l k v r) = bh (T c l k v r) := by
  unfold balance
  split
  all_goals
    simp only [consistentBlackHeight_T_iff, bh] at hl hr hb ⊢
    grind

theorem noRedRed_balance_left {l : Tree} {k v : Int} {r : Tree}
    (hl : noRedRedChildren l = true) (hr : noRedRed r = true) :
    noRedRed (balance B l k v r) = true := by
  unfold balance
  split
  · simp only [noRedRedChildren, noRedRed_T_iff, blackRoot, Bool.and_eq_true] at hl ⊢
    grind
  · simp only [noRedRedChildren, noRedRed_T_iff, blackRoot, Bool.and_eq_true] at hl ⊢
    grind
  · simp only [noRedRed_T_iff, blackRoot] at hr ⊢
    grind
  · simp only [noRedRed_T_iff, blackRoot] at hr ⊢
    grind
  · next tl _ _ _ _ _ _ _ _ h1 h2 _ _ =>
    rw [noRedRed_T_B]
    refine ⟨?_, hr⟩
    cases tl with
    | E => rfl
    | T cl l1 lk lv l2 =>
      cases cl with
      | B => simpa [noRedRedChildren, noRedRed] using hl
      | R =>
        simp only [noRedRedChildren, Bool.and_eq_true] at hl
        rw [noRedRed_T_R]
        refine ⟨?_, ?_, hl.1, hl.2⟩
        · cases l1 with
          | E => rfl
          | T c1 a x vx b =>
            cases c1 with
            | B => rfl
            | R => exact absurd rfl (h1 a x vx b lk lv l2 rfl)
        · cases l2 with
          | E => rfl
          | T c2 b y vy c =>
            cases c2 with
            | B => rfl
            | R => exact absurd rfl (h2 l1 lk lv b y vy c rfl)

theorem noRedRed_balance_right {l : Tree} {k v : Int} {r : Tree}
    (hl : noRedRed l = true) (hr : noRedRedChildren r = true) :
    noRedRed (balance B l k v r) = true := by
  unfold balance
  split
  · simp only [noRedRed_T_iff, blackRoot] at hl ⊢
    grind
  · simp only [noRedRed_T_iff, blackRoot] at hl ⊢
    grind
  · simp only [noRedRedChildren, noRedRed_T_iff, blackRoot, Bool.and_eq_true] at hr ⊢
    grind
  · simp only [noRedRedChildren, noRedRed_T_iff, blackRoot, Bool.and_eq_true] at hr ⊢
    grind
  · next _ _ _ tr _ _ _ _ _ _ _ h3 h4 =>
    rw [noRedRed_T_B]
    refine ⟨hl, ?_⟩
    cases tr with
    | E => rfl
    | T cr r1 rk rv r2 =>
      cases cr with
      | B => simpa [noRedRedChildren, noRedRed] using hr
      | R =>
        simp only [noRedRedChildren, Bool.and_eq_true] at hr
        rw [noRedRed_T_R]
        refine ⟨?_, ?_, hr.1, hr.2⟩
        · cases r1 with
          | E => rfl
          | T c1 b y vy c =>
            cases c1 with
            | B => rfl
            | R => exact absurd rfl (h3 b y vy c rk rv r2 rfl)
        · cases r2 with
          | E => rfl
          | T c2 c z vz d =>
            cases c2 with
            | B => rfl
            | R => exact absurd rfl (h4 r1 rk rv c z vz d rfl)

/-! ## `ins` and `insert` -/

theorem mem_toList_ins {p : Int × Int} {k v : Int} {t : Tree} (h : p ∈ toList (ins k v t)) :
    p.1 = k ∨ ∃ v', (p.1, v') ∈ toList t := by
  induction t with
  | E =>
    simp only [ins, toList, List.nil_append, List.append_nil, List.mem_singleton] at h
    left; simp [h]
  | T c l k' v' r ihl ihr =>
    simp only [ins] at h
    split at h
    · rw [toList_balance] at h
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at h
      rcases h with h | rfl | h
      · rcases ihl h with h | ⟨w, hw⟩
        · exact Or.inl h
        · exact Or.inr ⟨w, by simp [toList, hw]⟩
      · exact Or.inr ⟨v', by simp [toList]⟩
      · exact Or.inr ⟨p.2, by simp [toList, h]⟩
    · split at h
      · rw [toList_balance] at h
        simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at h
        rcases h with h | rfl | h
        · exact Or.inr ⟨p.2, by simp [toList, h]⟩
        · exact Or.inr ⟨v', by simp [toList]⟩
        · rcases ihr h with h | ⟨w, hw⟩
          · exact Or.inl h
          · exact Or.inr ⟨w, by simp [toList, hw]⟩
      · simp only [toList, List.append_assoc, List.singleton_append, List.mem_append,
          List.mem_cons] at h
        rcases h with h | rfl | h
        · exact Or.inr ⟨p.2, by simp [toList, h]⟩
        · exact Or.inr ⟨v', by simp [toList]⟩
        · exact Or.inr ⟨p.2, by simp [toList, h]⟩

theorem isBST_ins (k v : Int) {t : Tree} (h : isBST t = true) : isBST (ins k v t) = true := by
  induction t with
  | E => simp [ins, isBST, every]
  | T c l k' v' r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff c l k' v' r).mp h
    simp only [ins]
    split
    · apply isBST_balance
      refine (isBST_T_iff c _ k' v' r).mpr ⟨ihl hl, hr, fun p hp => ?_, hrk⟩
      rcases mem_toList_ins hp with hp | ⟨w, hw⟩
      · omega
      · exact hlk (p.1, w) hw
    · split
      · apply isBST_balance
        refine (isBST_T_iff c l k' v' _).mpr ⟨hl, ihr hr, hlk, fun p hp => ?_⟩
        rcases mem_toList_ins hp with hp | ⟨w, hw⟩
        · omega
        · exact hrk (p.1, w) hw
      · exact (isBST_T_iff c l k' v r).mpr ⟨hl, hr, hlk, hrk⟩

theorem find_ins (k v k2 : Int) {t : Tree} (h : isBST t = true) :
    find k2 (ins k v t) = if k = k2 then some v else find k2 t := by
  induction t with
  | E =>
    simp only [ins, find]
    grind
  | T c l k' v' r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff c l k' v' r).mp h
    simp only [ins]
    split
    · next hlt =>
      have hbst : isBST (T c (ins k v l) k' v' r) = true := by
        refine (isBST_T_iff c _ k' v' r).mpr ⟨isBST_ins k v hl, hr, fun p hp => ?_, hrk⟩
        rcases mem_toList_ins hp with hp | ⟨w, hw⟩
        · omega
        · exact hlk (p.1, w) hw
      rw [find_balance hbst]
      simp only [find, ihl hl]
      grind
    · split
      · next _ hgt =>
        have hbst : isBST (T c l k' v' (ins k v r)) = true := by
          refine (isBST_T_iff c l k' v' _).mpr ⟨hl, isBST_ins k v hr, hlk, fun p hp => ?_⟩
          rcases mem_toList_ins hp with hp | ⟨w, hw⟩
          · omega
          · exact hrk (p.1, w) hw
        rw [find_balance hbst]
        simp only [find, ihr hr]
        grind
      · simp only [find]
        grind

theorem toList_ins (k v : Int) {t : Tree} (h : isBST t = true) :
    toList (ins k v t) = L_insert (k, v) (deleteKey k (toList t)) := by
  apply eq_of_sorted_of_L_find_eq (sorted_toList (isBST_ins k v h))
    (sorted_L_insert _ (sorted_deleteKey k (sorted_toList h)))
  intro k2
  rw [← find_eq_L_find k2 (isBST_ins k v h), find_ins k v k2 h, L_find_L_insert,
    L_find_deleteKey, find_eq_L_find k2 h]
  split <;> rfl

theorem consistentBlackHeight_ins (k v : Int) {t : Tree} (h : consistentBlackHeight t = true) :
    consistentBlackHeight (ins k v t) = true ∧ bh (ins k v t) = bh t := by
  induction t with
  | E => simp [ins, consistentBlackHeight, blackHeightGo, bh]
  | T c l k' v' r ihl ihr =>
    obtain ⟨hl, hr, hbh⟩ := (consistentBlackHeight_T_iff c l k' v' r).mp h
    simp only [ins]
    split
    · obtain ⟨h1, h2⟩ := ihl hl
      obtain ⟨h3, h4⟩ := consistentBlackHeight_balance (c := c) (k := k') (v := v') h1 hr (by omega)
      refine ⟨h3, ?_⟩
      rw [h4]
      cases c <;> simp [bh, h2]
    · split
      · obtain ⟨h1, h2⟩ := ihr hr
        obtain ⟨h3, h4⟩ := consistentBlackHeight_balance (c := c) (k := k') (v := v') hl h1 (by omega)
        refine ⟨h3, ?_⟩
        rw [h4]
        cases c <;> rfl
      · refine ⟨(consistentBlackHeight_T_iff c l k' v r).mpr ⟨hl, hr, hbh⟩, ?_⟩
        cases c <;> rfl

theorem noRedRed_ins (k v : Int) {t : Tree} (h : noRedRed t = true) :
    noRedRedChildren (ins k v t) = true ∧ (blackRoot t = true → noRedRed (ins k v t) = true) := by
  induction t with
  | E =>
    simp [ins, noRedRedChildren, noRedRed, blackRoot]
  | T c l k' v' r ihl ihr =>
    obtain ⟨hl, hr, hc⟩ := (noRedRed_T_iff c l k' v' r).mp h
    obtain ⟨hl2, hl1⟩ := ihl hl
    obtain ⟨hr2, hr1⟩ := ihr hr
    cases c with
    | R =>
      obtain ⟨hbl, hbr⟩ := hc rfl
      simp only [ins, blackRoot, Bool.false_eq_true, false_implies, and_true]
      split
      · simp [balance, noRedRedChildren, hl1 hbl, hr]
      · split
        · simp [balance, noRedRedChildren, hl, hr1 hbr]
        · simp [noRedRedChildren, hl, hr]
    | B =>
      simp only [ins, blackRoot, true_implies]
      split
      · have hbal := noRedRed_balance_left (k := k') (v := v') hl2 hr
        exact ⟨noRedRedChildren_of_noRedRed hbal, hbal⟩
      · split
        · have hbal := noRedRed_balance_right (k := k') (v := v') hl hr2
          exact ⟨noRedRedChildren_of_noRedRed hbal, hbal⟩
        · have hnode : noRedRed (T B l k' v r) = true := (noRedRed_T_B l k' v r).mpr ⟨hl, hr⟩
          exact ⟨noRedRedChildren_of_noRedRed hnode, hnode⟩

/-- `insert` preserves `isBST`. -/
theorem isBST_insert (k v : Int) {t : Tree} (h : isBST t = true) :
    isBST (insert k v t) = true := by
  rw [insert, isBST_blacken]
  exact isBST_ins k v h

/-- `insert` preserves `isRBT`. -/
theorem isRBT_insert (k v : Int) {t : Tree} (h : isRBT t = true) :
    isRBT (insert k v t) = true := by
  obtain ⟨hb, hh, hc⟩ := (isRBT_iff t).mp h
  rw [isRBT_iff, insert]
  exact ⟨by rw [isBST_blacken]; exact isBST_ins k v hb,
    consistentBlackHeight_blacken (consistentBlackHeight_ins k v hh).1,
    noRedRed_blacken (noRedRed_ins k v hc).1⟩

/-- `insert` satisfies the lookup postcondition on any BST (in particular any RBT). -/
theorem find_insert (k v k2 : Int) {t : Tree} (h : isBST t = true) :
    find k2 (insert k v t) = if k = k2 then some v else find k2 t := by
  rw [insert, find_blacken]
  exact find_ins k v k2 h

/-- `insert` implements the sorted-list model on any BST (in particular any RBT). -/
theorem toList_insert (k v : Int) {t : Tree} (h : isBST t = true) :
    toList (insert k v t) = L_insert (k, v) (deleteKey k (toList t)) := by
  rw [insert, toList_blacken]
  exact toList_ins k v h

/-! ## Deletion: in-order list model -/

theorem toList_redden {t t' : Tree} (h : redden t = some t') : toList t' = toList t := by
  cases t with
  | E => simp [redden] at h
  | T c l k v r =>
    cases c with
    | R => simp [redden] at h
    | B =>
      simp only [redden, Option.some.injEq] at h
      subst h
      rfl

theorem toList_balLeft {l : Tree} {k v : Int} {r t' : Tree}
    (h : balLeft l k v r = some t') :
    toList t' = toList l ++ [(k, v)] ++ toList r := by
  unfold balLeft at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp [toList, List.append_assoc]
  · simp only [Option.some.injEq] at h
    subst h
    simp [toList_balance, toList, List.append_assoc]
  · simp only [Bind.bind, Option.bind] at h
    split at h
    · simp at h
    · next hred =>
      simp only [Option.some.injEq] at h
      subst h
      simp [toList_balance, toList, toList_redden hred, List.append_assoc]
  · simp at h

theorem toList_balRight {l : Tree} {k v : Int} {r t' : Tree}
    (h : balRight l k v r = some t') :
    toList t' = toList l ++ [(k, v)] ++ toList r := by
  unfold balRight at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp [toList, List.append_assoc]
  · simp only [Option.some.injEq] at h
    subst h
    simp [toList_balance, toList, List.append_assoc]
  · simp only [Bind.bind, Option.bind] at h
    split at h
    · simp at h
    · next hred =>
      simp only [Option.some.injEq] at h
      subst h
      simp [toList_balance, toList, toList_redden hred, List.append_assoc]
  · simp at h

theorem toList_join_ (f : Nat) :
    ∀ {a b t' : Tree}, _join a b f = some t' → toList t' = toList a ++ toList b := by
  induction f with
  | zero =>
    intro a b t' h
    simp [_join] at h
  | succ f ih =>
    intro a b t' h
    cases a with
    | E =>
      simp only [_join, Option.some.injEq] at h
      subst h; rfl
    | T ca a1 ak av a2 =>
      cases b with
      | E =>
        cases ca <;> simp only [_join, Option.some.injEq] at h <;> subst h <;> simp [toList]
      | T cb b1 bk bv b2 =>
        cases ca <;> cases cb
        · -- R, R
          simp only [_join] at h
          cases hj : _join a2 b1 f with
          | none => simp [hj] at h
          | some bc =>
            have hbc := ih hj
            have hgoal : toList (T R a1 ak av a2) ++ toList (T R b1 bk bv b2) =
                toList a1 ++ [(ak, av)] ++ toList bc ++ [(bk, bv)] ++ toList b2 := by
              rw [hbc]; simp [toList, List.append_assoc]
            rw [hgoal]
            simp only [hj] at h
            cases bc with
            | E =>
              simp only [Option.some.injEq] at h; subst h
              simp [toList, List.append_assoc]
            | T cbc b' z vz c' =>
              cases cbc <;> (simp only [Option.some.injEq] at h; subst h; simp [toList, List.append_assoc])
        · -- R, B
          simp only [_join] at h
          cases hj : _join a2 (T B b1 bk bv b2) f with
          | none => simp [hj] at h
          | some t'' =>
            have ht'' := ih hj
            simp only [hj, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
            simp only [toList, ht'', List.append_assoc]
        · -- B, R
          simp only [_join] at h
          cases hj : _join (T B a1 ak av a2) b1 f with
          | none => simp [hj] at h
          | some t'' =>
            have ht'' := ih hj
            simp only [hj, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
            simp only [toList, ht'', List.append_assoc]
        · -- B, B
          simp only [_join] at h
          cases hj : _join a2 b1 f with
          | none => simp [hj] at h
          | some bc =>
            have hbc := ih hj
            have hgoal : toList (T B a1 ak av a2) ++ toList (T B b1 bk bv b2) =
                toList a1 ++ [(ak, av)] ++ toList bc ++ [(bk, bv)] ++ toList b2 := by
              rw [hbc]; simp [toList, List.append_assoc]
            rw [hgoal]
            simp only [hj] at h
            cases bc with
            | E =>
              rw [toList_balLeft h]
              simp [toList, List.append_assoc]
            | T cbc b' z vz c' =>
              cases cbc with
              | R =>
                simp only [Option.some.injEq] at h; subst h
                simp [toList, List.append_assoc]
              | B =>
                rw [toList_balLeft h]
                simp [toList, List.append_assoc]

theorem deleteKey_toList_node (x : Int) {c : Color} {a : Tree} {y vy : Int} {b : Tree}
    (h : isBST (T c a y vy b) = true) :
    deleteKey x (toList (T c a y vy b)) =
      if x < y then deleteKey x (toList a) ++ [(y, vy)] ++ toList b
      else if y < x then toList a ++ [(y, vy)] ++ deleteKey x (toList b)
      else toList a ++ toList b := by
  obtain ⟨_, _, ha, hb⟩ := (isBST_T_iff c a y vy b).mp h
  simp only [toList, deleteKey_append, deleteKey_cons, deleteKey_nil]
  by_cases hlt : x < y
  · have hne : y ≠ x := by omega
    have hdb : deleteKey x (toList b) = toList b :=
      deleteKey_of_forall_ne (fun p hp => by have := hb p hp; omega)
    simp [hlt, hne, hdb]
  · by_cases hgt : y < x
    · have hne : y ≠ x := by omega
      have hda : deleteKey x (toList a) = toList a :=
        deleteKey_of_forall_ne (fun p hp => by have := ha p hp; omega)
      simp [hlt, hgt, hne, hda]
    · have heq : y = x := by omega
      subst heq
      have hda : deleteKey y (toList a) = toList a :=
        deleteKey_of_forall_ne (fun p hp => by have := ha p hp; omega)
      have hdb : deleteKey y (toList b) = toList b :=
        deleteKey_of_forall_ne (fun p hp => by have := hb p hp; omega)
      simp [hlt, hda, hdb]

theorem toList_del_mutual (x : Int) (f : Nat) :
    (∀ {t t' : Tree}, isBST t = true → del x t f = some t' →
      toList t' = deleteKey x (toList t)) ∧
    (∀ {dl : Tree} {dy dvy : Int} {dr t' : Tree}, isBST dl = true →
      delLeft x dl dy dvy dr f = some t' →
      toList t' = deleteKey x (toList dl) ++ [(dy, dvy)] ++ toList dr) ∧
    (∀ {dl : Tree} {dy dvy : Int} {dr t' : Tree}, isBST dr = true →
      delRight x dl dy dvy dr f = some t' →
      toList t' = toList dl ++ [(dy, dvy)] ++ deleteKey x (toList dr)) := by
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro t t' _ h; simp [del] at h
    · intro dl dy dvy dr t' _ h; simp [delLeft] at h
    · intro dl dy dvy dr t' _ h; simp [delRight] at h
  | succ f ih =>
    obtain ⟨ihd, ihl, ihr⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro t t' ht h
      cases t with
      | E =>
        simp only [del, Option.some.injEq] at h; subst h; rfl
      | T c a y vy b =>
        rw [deleteKey_toList_node x ht]
        obtain ⟨ha, hb, _, _⟩ := (isBST_T_iff c a y vy b).mp ht
        simp only [del] at h
        split at h
        · next hlt =>
          simp only [hlt, ite_true]
          exact ihl ha h
        · next hlt =>
          split at h
          · next hgt =>
            simp only [hlt, hgt, ite_false, ite_true]
            exact ihr hb h
          · next hgt =>
            simp only [hlt, hgt, ite_false]
            exact toList_join_ fuel h
    · intro dl dy dvy dr t' hdl h
      cases dl with
      | E =>
        simp only [delLeft] at h
        cases hd : del x E f with
        | none => simp [hd] at h
        | some s =>
          simp only [hd, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
          simp [toList, ihd hdl hd]
      | T cl al ax avx ar =>
        cases cl with
        | R =>
          simp only [delLeft] at h
          cases hd : del x (T R al ax avx ar) f with
          | none => simp [hd] at h
          | some s =>
            simp only [hd, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
            simp [toList, ihd hdl hd]
        | B =>
          simp only [delLeft] at h
          cases hd : del x (T B al ax avx ar) f with
          | none => simp [hd] at h
          | some s =>
            simp only [hd, Bind.bind, Option.bind] at h
            rw [toList_balLeft h, ihd hdl hd]
    · intro dl dy dvy dr t' hdr h
      cases dr with
      | E =>
        simp only [delRight] at h
        cases hd : del x E f with
        | none => simp [hd] at h
        | some s =>
          simp only [hd, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
          simp [toList, ihd hdr hd]
      | T cr bl bx bvx br =>
        cases cr with
        | R =>
          simp only [delRight] at h
          cases hd : del x (T R bl bx bvx br) f with
          | none => simp [hd] at h
          | some s =>
            simp only [hd, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
            simp [toList, ihd hdr hd]
        | B =>
          simp only [delRight] at h
          cases hd : del x (T B bl bx bvx br) f with
          | none => simp [hd] at h
          | some s =>
            simp only [hd, Bind.bind, Option.bind] at h
            rw [toList_balRight h, ihd hdr hd]

theorem toList_del {x : Int} {f : Nat} {t t' : Tree} (ht : isBST t = true)
    (h : del x t f = some t') : toList t' = deleteKey x (toList t) :=
  (toList_del_mutual x f).1 ht h

/-! ## Deletion: color and black-height invariants, and totality under fuel -/

theorem balLeft_inv {l : Tree} {k v : Int} {r : Tree}
    (hl : consistentBlackHeight l = true) (hr : consistentBlackHeight r = true)
    (hb : bh l + 1 = bh r) (cl : noRedRedChildren l = true) (cr : noRedRed r = true) :
    ∃ t', balLeft l k v r = some t' ∧
      consistentBlackHeight t' = true ∧ bh t' = bh r ∧
      noRedRedChildren t' = true ∧ (blackRoot r = true → noRedRed t' = true) := by
  by_cases hred : blackRoot l = true
  · have nrl : noRedRed l = true := noRedRed_of_blackRoot_of_noRedRedChildren hred cl
    cases r with
    | E => simp [bh] at hb
    | T cr' r1 rk rv r2 =>
      cases cr' with
      | B =>
        obtain ⟨hr1, hr2, hbr⟩ := (consistentBlackHeight_T_iff B r1 rk rv r2).mp hr
        obtain ⟨cr1, cr2⟩ := (noRedRed_T_B r1 rk rv r2).mp cr
        have htr : consistentBlackHeight (T R r1 rk rv r2) = true :=
          (consistentBlackHeight_T_iff R r1 rk rv r2).mpr ⟨hr1, hr2, hbr⟩
        have hbh : bh l = bh (T R r1 rk rv r2) := by simp [bh] at hb ⊢; omega
        obtain ⟨hcb, hbb⟩ := consistentBlackHeight_balance (c := B) (k := k) (v := v) hl htr hbh
        have hnr : noRedRed (balance B l k v (T R r1 rk rv r2)) = true :=
          noRedRed_balance_right nrl (by simp [noRedRedChildren, cr1, cr2])
        refine ⟨balance B l k v (T R r1 rk rv r2), ?_, hcb, ?_,
          noRedRedChildren_of_noRedRed hnr, fun _ => hnr⟩
        · cases l with
          | E => rfl
          | T cl' l1 lk lv l2 =>
            cases cl' with
            | R => simp [blackRoot] at hred
            | B => rfl
        · rw [hbb]; simp [bh] at hb ⊢; omega
      | R =>
        obtain ⟨hr1, hr2, hbr⟩ := (consistentBlackHeight_T_iff R r1 rk rv r2).mp hr
        obtain ⟨hbr1, hbr2, cr1, cr2⟩ := (noRedRed_T_R r1 rk rv r2).mp cr
        cases r1 with
        | E => simp [bh] at hb
        | T c1 a y vy b =>
          cases c1 with
          | R => simp [blackRoot] at hbr1
          | B =>
            cases r2 with
            | E => simp [bh] at hb hbr
            | T c2 c21 zc vc c22 =>
              cases c2 with
              | R => simp [blackRoot] at hbr2
              | B =>
                obtain ⟨ha, hb', hab⟩ := (consistentBlackHeight_T_iff B a y vy b).mp hr1
                obtain ⟨hc1, hc2, hcc⟩ := (consistentBlackHeight_T_iff B c21 zc vc c22).mp hr2
                obtain ⟨ca, cb⟩ := (noRedRed_T_B a y vy b).mp cr1
                obtain ⟨cc1, cc2⟩ := (noRedRed_T_B c21 zc vc c22).mp cr2
                have htr2 : consistentBlackHeight (T R c21 zc vc c22) = true :=
                  (consistentBlackHeight_T_iff R c21 zc vc c22).mpr ⟨hc1, hc2, hcc⟩
                have hbb' : bh b = bh (T R c21 zc vc c22) := by simp [bh] at hbr hab ⊢; omega
                obtain ⟨hcb, hbb⟩ :=
                  consistentBlackHeight_balance (c := B) (k := rk) (v := rv) hb' htr2 hbb'
                have hnr_r : noRedRed (balance B b rk rv (T R c21 zc vc c22)) = true :=
                  noRedRed_balance_right cb (by simp [noRedRedChildren, cc1, cc2])
                have hnr_l : noRedRed (T B l k v a) = true :=
                  (noRedRed_T_B l k v a).mpr ⟨nrl, ca⟩
                refine ⟨T R (T B l k v a) y vy (balance B b rk rv (T R c21 zc vc c22)), ?_,
                  ?_, ?_, ?_, ?_⟩
                · cases l with
                  | E => rfl
                  | T cl' l1 lk lv l2 =>
                    cases cl' with
                    | R => simp [blackRoot] at hred
                    | B => rfl
                · rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff]
                  refine ⟨⟨hl, ha, ?_⟩, hcb, ?_⟩
                  · simp [bh] at hb; omega
                  · rw [hbb]; simp [bh] at hb hab ⊢; omega
                · simp [bh] at hb ⊢; omega
                · simp [noRedRedChildren, hnr_l, hnr_r]
                · simp [blackRoot]
  · cases l with
    | E => simp [blackRoot] at hred
    | T cl' l1 lk lv l2 =>
      cases cl' with
      | B => simp [blackRoot] at hred
      | R =>
        obtain ⟨hl1, hl2, hbl⟩ := (consistentBlackHeight_T_iff R l1 lk lv l2).mp hl
        simp only [noRedRedChildren, Bool.and_eq_true] at cl
        refine ⟨T R (T B l1 lk lv l2) k v r, rfl, ?_, ?_, ?_, ?_⟩
        · rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff]
          refine ⟨⟨hl1, hl2, hbl⟩, hr, ?_⟩
          simp [bh] at hb ⊢; omega
        · simp [bh] at hb ⊢; omega
        · simp [noRedRedChildren, noRedRed_T_B, cl.1, cl.2, cr]
        · intro hbr
          rw [noRedRed_T_R]
          exact ⟨rfl, hbr, (noRedRed_T_B l1 lk lv l2).mpr cl, cr⟩

theorem balRight_inv {l : Tree} {k v : Int} {r : Tree}
    (hl : consistentBlackHeight l = true) (hr : consistentBlackHeight r = true)
    (hb : bh l = bh r + 1) (cl : noRedRed l = true) (cr : noRedRedChildren r = true) :
    ∃ t', balRight l k v r = some t' ∧
      consistentBlackHeight t' = true ∧ bh t' = bh l ∧
      noRedRedChildren t' = true ∧ (blackRoot l = true → noRedRed t' = true) := by
  by_cases hred : blackRoot r = true
  · have nrr : noRedRed r = true := noRedRed_of_blackRoot_of_noRedRedChildren hred cr
    cases l with
    | E => simp [bh] at hb
    | T cl' l1 lk lv l2 =>
      cases cl' with
      | B =>
        obtain ⟨hl1, hl2, hbl⟩ := (consistentBlackHeight_T_iff B l1 lk lv l2).mp hl
        obtain ⟨cl1, cl2⟩ := (noRedRed_T_B l1 lk lv l2).mp cl
        have htl : consistentBlackHeight (T R l1 lk lv l2) = true :=
          (consistentBlackHeight_T_iff R l1 lk lv l2).mpr ⟨hl1, hl2, hbl⟩
        have hbh : bh (T R l1 lk lv l2) = bh r := by simp [bh] at hb ⊢; omega
        obtain ⟨hcb, hbb⟩ := consistentBlackHeight_balance (c := B) (k := k) (v := v) htl hr hbh
        have hnr : noRedRed (balance B (T R l1 lk lv l2) k v r) = true :=
          noRedRed_balance_left (by simp [noRedRedChildren, cl1, cl2]) nrr
        refine ⟨balance B (T R l1 lk lv l2) k v r, ?_, hcb, ?_,
          noRedRedChildren_of_noRedRed hnr, fun _ => hnr⟩
        · cases r with
          | E => rfl
          | T cr' r1 rk rv r2 =>
            cases cr' with
            | R => simp [blackRoot] at hred
            | B => rfl
        · rw [hbb]; simp [bh] at hb ⊢
      | R =>
        obtain ⟨hl1, hl2, hbl⟩ := (consistentBlackHeight_T_iff R l1 lk lv l2).mp hl
        obtain ⟨hbl1, hbl2, cl1, cl2⟩ := (noRedRed_T_R l1 lk lv l2).mp cl
        cases l2 with
        | E => simp [bh] at hb hbl; omega
        | T c2 b1 by' bv b2 =>
          cases c2 with
          | R => simp [blackRoot] at hbl2
          | B =>
            cases l1 with
            | E => simp [bh] at hb
            | T c1 a1 ax av a2 =>
              cases c1 with
              | R => simp [blackRoot] at hbl1
              | B =>
                obtain ⟨ha1, ha2, haa⟩ := (consistentBlackHeight_T_iff B a1 ax av a2).mp hl1
                obtain ⟨hb1, hb2, hbb'⟩ := (consistentBlackHeight_T_iff B b1 by' bv b2).mp hl2
                obtain ⟨ca1, ca2⟩ := (noRedRed_T_B a1 ax av a2).mp cl1
                obtain ⟨cb1, cb2⟩ := (noRedRed_T_B b1 by' bv b2).mp cl2
                have htl1 : consistentBlackHeight (T R a1 ax av a2) = true :=
                  (consistentBlackHeight_T_iff R a1 ax av a2).mpr ⟨ha1, ha2, haa⟩
                have hbh1 : bh (T R a1 ax av a2) = bh b1 := by simp [bh] at hbl ⊢; omega
                obtain ⟨hcb, hbb⟩ :=
                  consistentBlackHeight_balance (c := B) (k := lk) (v := lv) htl1 hb1 hbh1
                have hnr_l : noRedRed (balance B (T R a1 ax av a2) lk lv b1) = true :=
                  noRedRed_balance_left (by simp [noRedRedChildren, ca1, ca2]) cb1
                have hnr_r : noRedRed (T B b2 k v r) = true :=
                  (noRedRed_T_B b2 k v r).mpr ⟨cb2, nrr⟩
                refine ⟨T R (balance B (T R a1 ax av a2) lk lv b1) by' bv (T B b2 k v r), ?_,
                  ?_, ?_, ?_, ?_⟩
                · cases r with
                  | E => rfl
                  | T cr' r1 rk rv r2 =>
                    cases cr' with
                    | R => simp [blackRoot] at hred
                    | B => rfl
                · rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff]
                  refine ⟨hcb, ⟨hb2, hr, ?_⟩, ?_⟩
                  · simp [bh] at hb hbl hbb'; omega
                  · rw [hbb]; simp [bh] at hb hbl hbb' ⊢; omega
                · simp only [bh]; rw [hbb]; simp [bh] at hb ⊢
                · simp [noRedRedChildren, hnr_l, hnr_r]
                · simp [blackRoot]
  · cases r with
    | E => simp [blackRoot] at hred
    | T cr' r1 rk rv r2 =>
      cases cr' with
      | B => simp [blackRoot] at hred
      | R =>
        obtain ⟨hr1, hr2, hbr⟩ := (consistentBlackHeight_T_iff R r1 rk rv r2).mp hr
        simp only [noRedRedChildren, Bool.and_eq_true] at cr
        refine ⟨T R l k v (T B r1 rk rv r2), ?_, ?_, ?_, ?_, ?_⟩
        · cases l with
          | E => rfl
          | T cl' l1 lk lv l2 =>
            cases cl' with
            | B => rfl
            | R =>
              cases l2 with
              | E => rfl
              | T c2 _ _ _ _ => cases c2 <;> rfl
        · rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff]
          refine ⟨hl, ⟨hr1, hr2, hbr⟩, ?_⟩
          simp [bh] at hb ⊢; omega
        · simp [bh]
        · simp [noRedRedChildren, noRedRed_T_B, cl, cr.1, cr.2]
        · intro hbl
          rw [noRedRed_T_R]
          exact ⟨hbl, rfl, cl, (noRedRed_T_B r1 rk rv r2).mpr cr⟩

theorem join_inv (f : Nat) :
    ∀ {a b : Tree}, size a + size b < f →
      consistentBlackHeight a = true → consistentBlackHeight b = true →
      bh a = bh b → noRedRed a = true → noRedRed b = true →
      ∃ t', _join a b f = some t' ∧
        consistentBlackHeight t' = true ∧ bh t' = bh a ∧
        noRedRedChildren t' = true ∧
        (blackRoot a = true → blackRoot b = true → noRedRed t' = true) := by
  induction f with
  | zero => intro a b hf; omega
  | succ f ih =>
    intro a b hf ha hb hab ca cb
    cases a with
    | E =>
      exact ⟨b, rfl, hb, hab.symm, noRedRedChildren_of_noRedRed cb, fun _ _ => cb⟩
    | T ca' a1 ak av a2 =>
      cases b with
      | E =>
        refine ⟨T ca' a1 ak av a2, ?_, ha, rfl, noRedRedChildren_of_noRedRed ca, fun _ _ => ca⟩
        cases ca' <;> rfl
      | T cb' b1 bk bv b2 =>
        simp only [size] at hf
        cases ca' <;> cases cb'
        · -- R, R
          obtain ⟨ha1, ha2, hba⟩ := (consistentBlackHeight_T_iff R a1 ak av a2).mp ha
          obtain ⟨hb1, hb2, hbb⟩ := (consistentBlackHeight_T_iff R b1 bk bv b2).mp hb
          obtain ⟨hba1, hba2, ca1, ca2⟩ := (noRedRed_T_R a1 ak av a2).mp ca
          obtain ⟨hbb1, hbb2, cb1, cb2⟩ := (noRedRed_T_R b1 bk bv b2).mp cb
          have hbh : bh a2 = bh b1 := by simp [bh] at hab; omega
          obtain ⟨bc, hj, hbc_h, hbc_bh, _, hbc_c⟩ := ih (by omega) ha2 hb1 hbh ca2 cb1
          have ibc : noRedRed bc = true := hbc_c hba2 hbb1
          cases bc with
          | E =>
            refine ⟨T R a1 ak av (T R E bk bv b2), by simp [_join, hj], ?_, ?_, ?_, ?_⟩
            · rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff]
              refine ⟨ha1, ⟨rfl, hb2, ?_⟩, ?_⟩ <;> simp [bh] at hbc_bh hba hbb hab ⊢ <;> omega
            · rfl
            · simp [noRedRedChildren, ca1, noRedRed_T_R, hbb2, cb2]
              exact ⟨rfl, rfl⟩
            · simp [blackRoot]
          | T cbc b' z vz c' =>
            cases cbc with
            | R =>
              obtain ⟨hb', hc', hbc'⟩ := (consistentBlackHeight_T_iff R b' z vz c').mp hbc_h
              obtain ⟨hbb', hbc'', cb', cc'⟩ := (noRedRed_T_R b' z vz c').mp ibc
              refine ⟨T R (T R a1 ak av b') z vz (T R c' bk bv b2), by simp [_join, hj],
                ?_, ?_, ?_, ?_⟩
              · rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff,
                  consistentBlackHeight_T_iff]
                refine ⟨⟨ha1, hb', ?_⟩, ⟨hc', hb2, ?_⟩, ?_⟩ <;>
                  simp [bh] at hbc_bh hba hbb hab hbc' ⊢ <;> omega
              · simp [bh]
              · simp [noRedRedChildren, noRedRed_T_R, hba1, hbb', hbc'', hbb2, ca1, cb', cc', cb2]
              · simp [blackRoot]
            | B =>
              refine ⟨T R a1 ak av (T R (T B b' z vz c') bk bv b2), by simp [_join, hj],
                ?_, ?_, ?_, ?_⟩
              · rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff]
                refine ⟨ha1, ⟨hbc_h, hb2, ?_⟩, ?_⟩ <;>
                  simp [bh] at hbc_bh hba hbb hab ⊢ <;> omega
              · rfl
              · simp [noRedRedChildren, ca1, noRedRed_T_R, hbb2, ibc, cb2]
                rfl
              · simp [blackRoot]
        · -- R, B
          obtain ⟨ha1, ha2, hba⟩ := (consistentBlackHeight_T_iff R a1 ak av a2).mp ha
          obtain ⟨hba1, hba2, ca1, ca2⟩ := (noRedRed_T_R a1 ak av a2).mp ca
          have hbh : bh a2 = bh (T B b1 bk bv b2) := by simp [bh] at hab ⊢; omega
          obtain ⟨t'', hj, ht_h, ht_bh, _, ht_c⟩ :=
            ih (b := T B b1 bk bv b2) (by simp [size]; omega) ha2 hb hbh ca2 cb
          have it : noRedRed t'' = true := ht_c hba2 rfl
          refine ⟨T R a1 ak av t'', by simp [_join, hj], ?_, ?_, ?_, ?_⟩
          · rw [consistentBlackHeight_T_iff]
            exact ⟨ha1, ht_h, by omega⟩
          · rfl
          · simp [noRedRedChildren, ca1, it]
          · simp [blackRoot]
        · -- B, R
          obtain ⟨hb1, hb2, hbb⟩ := (consistentBlackHeight_T_iff R b1 bk bv b2).mp hb
          obtain ⟨hbb1, hbb2, cb1, cb2⟩ := (noRedRed_T_R b1 bk bv b2).mp cb
          have hbh : bh (T B a1 ak av a2) = bh b1 := by simp [bh] at hab ⊢; omega
          obtain ⟨t'', hj, ht_h, ht_bh, _, ht_c⟩ :=
            ih (a := T B a1 ak av a2) (by simp [size]; omega) ha hb1 hbh ca cb1
          have it : noRedRed t'' = true := ht_c rfl hbb1
          refine ⟨T R t'' bk bv b2, by simp [_join, hj], ?_, ?_, ?_, ?_⟩
          · rw [consistentBlackHeight_T_iff]
            exact ⟨ht_h, hb2, by simp [bh] at hab ht_bh ⊢; omega⟩
          · simp [bh, ht_bh]
          · simp [noRedRedChildren, it, cb2]
          · simp [blackRoot]
        · -- B, B
          obtain ⟨ha1, ha2, hba⟩ := (consistentBlackHeight_T_iff B a1 ak av a2).mp ha
          obtain ⟨hb1, hb2, hbb⟩ := (consistentBlackHeight_T_iff B b1 bk bv b2).mp hb
          obtain ⟨ca1, ca2⟩ := (noRedRed_T_B a1 ak av a2).mp ca
          obtain ⟨cb1, cb2⟩ := (noRedRed_T_B b1 bk bv b2).mp cb
          have hbh : bh a2 = bh b1 := by simp [bh] at hab; omega
          obtain ⟨bc, hj, hbc_h, hbc_bh, hbc_c2, _⟩ := ih (by omega) ha2 hb1 hbh ca2 cb1
          by_cases hred : blackRoot bc = true
          · have ibc : noRedRed bc = true :=
              noRedRed_of_blackRoot_of_noRedRedChildren hred hbc_c2
            have hr_h : consistentBlackHeight (T B bc bk bv b2) = true :=
              (consistentBlackHeight_T_iff B bc bk bv b2).mpr ⟨hbc_h, hb2, by omega⟩
            have hr_c : noRedRed (T B bc bk bv b2) = true :=
              (noRedRed_T_B bc bk bv b2).mpr ⟨ibc, cb2⟩
            have hbl_bh : bh a1 + 1 = bh (T B bc bk bv b2) := by simp [bh]; omega
            obtain ⟨t', hbl, ht_h, ht_bh, ht_c2, ht_c⟩ :=
              balLeft_inv (k := ak) (v := av) ha1 hr_h hbl_bh (noRedRedChildren_of_noRedRed ca1) hr_c
            refine ⟨t', ?_, ht_h, ?_, ht_c2, fun _ _ => ht_c rfl⟩
            · cases bc with
              | E => simp [_join, hj, hbl]
              | T cbc b' z vz c' =>
                cases cbc with
                | R => simp [blackRoot] at hred
                | B => simp [_join, hj, hbl]
            · rw [ht_bh]; simp [bh]; omega
          · cases bc with
            | E => simp [blackRoot] at hred
            | T cbc b' z vz c' =>
              cases cbc with
              | B => simp [blackRoot] at hred
              | R =>
                obtain ⟨hb', hc', hbc'⟩ := (consistentBlackHeight_T_iff R b' z vz c').mp hbc_h
                simp only [noRedRedChildren, Bool.and_eq_true] at hbc_c2
                refine ⟨T R (T B a1 ak av b') z vz (T B c' bk bv b2), by simp [_join, hj],
                  ?_, ?_, ?_, ?_⟩
                · rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff,
                    consistentBlackHeight_T_iff]
                  refine ⟨⟨ha1, hb', ?_⟩, ⟨hc', hb2, ?_⟩, ?_⟩ <;>
                    simp [bh] at hbc_bh hba hbb hab hbc' ⊢ <;> omega
                · simp [bh]
                · simp [noRedRedChildren, noRedRed_T_B, ca1, hbc_c2.1, hbc_c2.2, cb2]
                · intro _ _
                  rw [noRedRed_T_R]
                  exact ⟨rfl, rfl, (noRedRed_T_B _ _ _ _).mpr ⟨ca1, hbc_c2.1⟩,
                    (noRedRed_T_B _ _ _ _).mpr ⟨hbc_c2.2, cb2⟩⟩

theorem del_E (x : Int) {f : Nat} (hf : 0 < f) : del x E f = some E := by
  cases f with
  | zero => omega
  | succ f' => rfl

theorem del_inv (x : Int) (f : Nat) :
    ∀ {t : Tree}, 2 * size t < f → size t < fuel →
      consistentBlackHeight t = true → noRedRed t = true →
      ∃ t', del x t f = some t' ∧ consistentBlackHeight t' = true ∧
        (colorOf t = R → bh t' = bh t ∧ noRedRed t' = true) ∧
        (colorOf t = B → bh t' = bh t - 1 ∧ noRedRedChildren t' = true) := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro t hf hfu ht ct
    cases f with
    | zero => omega
    | succ f' =>
      cases t with
      | E =>
        exact ⟨E, rfl, rfl, fun h => by simp [colorOf] at h, fun _ => ⟨rfl, rfl⟩⟩
      | T c a y vy b =>
        simp only [size] at hf hfu
        cases f' with
        | zero => omega
        | succ f'' =>
          obtain ⟨ha, hb, hab⟩ := (consistentBlackHeight_T_iff c a y vy b).mp ht
          obtain ⟨ca, cb, hcr⟩ := (noRedRed_T_iff c a y vy b).mp ct
          by_cases hlt : x < y
          · -- go left (`delLeft`)
            cases a with
            | E =>
              refine ⟨T R E y vy b, ?_, ?_, ?_, ?_⟩
              · simp [del, hlt, delLeft, del_E x (show 0 < f'' by omega)]
              · exact (consistentBlackHeight_T_iff R E y vy b).mpr ⟨rfl, hb, hab⟩
              · intro hc
                subst hc
                obtain ⟨_, hbb⟩ := hcr rfl
                exact ⟨rfl, (noRedRed_T_R E y vy b).mpr ⟨rfl, hbb, rfl, cb⟩⟩
              · intro hc
                subst hc
                exact ⟨by simp [bh], by simp [noRedRedChildren, noRedRed, cb]⟩
            | T ca' a1 ak av a2 =>
              cases ca' with
              | R =>
                obtain ⟨a', hd, hai, har, _⟩ :=
                  ih f'' (by omega) (t := T R a1 ak av a2) (by simp [size] at hf ⊢; omega)
                    (by simp [size] at hfu ⊢; omega) ha ca
                obtain ⟨hab', hac'⟩ := har rfl
                cases c with
                | R =>
                  obtain ⟨hba, _⟩ := hcr rfl
                  simp [blackRoot] at hba
                | B =>
                  refine ⟨T R a' y vy b, by simp [del, hlt, delLeft, hd], ?_,
                    fun h => by simp [colorOf] at h, ?_⟩
                  · exact (consistentBlackHeight_T_iff R a' y vy b).mpr ⟨hai, hb, by omega⟩
                  · intro _
                    exact ⟨by simp [bh, hab'], by simp [noRedRedChildren, hac', cb]⟩
              | B =>
                obtain ⟨a', hd, hai, _, hab_res⟩ :=
                  ih f'' (by omega) (t := T B a1 ak av a2) (by simp [size] at hf ⊢; omega)
                    (by simp [size] at hfu ⊢; omega) ha ca
                obtain ⟨hab', hac2⟩ := hab_res rfl
                have hbh_pos : bh a' + 1 = bh b := by simp [bh] at hab hab' ⊢; omega
                obtain ⟨t'', hbl, hti, htb, htc2, htc⟩ :=
                  balLeft_inv (k := y) (v := vy) hai hb hbh_pos hac2 cb
                refine ⟨t'', by simp [del, hlt, delLeft, hd, hbl], hti, ?_, ?_⟩
                · intro hc
                  cases c with
                  | B => simp [colorOf] at hc
                  | R =>
                    obtain ⟨_, hbb⟩ := hcr rfl
                    exact ⟨by simp [bh] at hab ⊢; omega, htc hbb⟩
                · intro hc
                  cases c with
                  | R => simp [colorOf] at hc
                  | B => exact ⟨by simp [bh] at hab ⊢; omega, htc2⟩
          · by_cases hgt : y < x
            · -- go right (`delRight`)
              cases b with
              | E =>
                refine ⟨T R a y vy E, ?_, ?_, ?_, ?_⟩
                · simp [del, hlt, hgt, delRight, del_E x (show 0 < f'' by omega)]
                · exact (consistentBlackHeight_T_iff R a y vy E).mpr ⟨ha, rfl, hab⟩
                · intro hc
                  subst hc
                  obtain ⟨hba, _⟩ := hcr rfl
                  exact ⟨rfl, (noRedRed_T_R a y vy E).mpr ⟨hba, rfl, ca, rfl⟩⟩
                · intro hc
                  subst hc
                  exact ⟨by simp [bh], by simp [noRedRedChildren, noRedRed, ca]⟩
              | T cb' b1 bk bv b2 =>
                cases cb' with
                | R =>
                  obtain ⟨b', hd, hbi, hbr, _⟩ :=
                    ih f'' (by omega) (t := T R b1 bk bv b2) (by simp [size] at hf ⊢; omega)
                      (by simp [size] at hfu ⊢; omega) hb cb
                  obtain ⟨hbb', hbc'⟩ := hbr rfl
                  cases c with
                  | R =>
                    obtain ⟨_, hbb⟩ := hcr rfl
                    simp [blackRoot] at hbb
                  | B =>
                    refine ⟨T R a y vy b', by simp [del, hlt, hgt, delRight, hd], ?_,
                      fun h => by simp [colorOf] at h, ?_⟩
                    · exact (consistentBlackHeight_T_iff R a y vy b').mpr ⟨ha, hbi, by omega⟩
                    · intro _
                      exact ⟨by simp [bh], by simp [noRedRedChildren, ca, hbc']⟩
                | B =>
                  obtain ⟨b', hd, hbi, _, hbb_res⟩ :=
                    ih f'' (by omega) (t := T B b1 bk bv b2) (by simp [size] at hf ⊢; omega)
                      (by simp [size] at hfu ⊢; omega) hb cb
                  obtain ⟨hbb', hbc2⟩ := hbb_res rfl
                  have hbh_pos : bh a = bh b' + 1 := by simp [bh] at hab hbb' ⊢; omega
                  obtain ⟨t'', hbr, hti, htb, htc2, htc⟩ :=
                    balRight_inv (k := y) (v := vy) ha hbi hbh_pos ca hbc2
                  refine ⟨t'', by simp [del, hlt, hgt, delRight, hd, hbr], hti, ?_, ?_⟩
                  · intro hc
                    cases c with
                    | B => simp [colorOf] at hc
                    | R =>
                      obtain ⟨hba, _⟩ := hcr rfl
                      exact ⟨by simp [bh]; omega, htc hba⟩
                  · intro hc
                    cases c with
                    | R => simp [colorOf] at hc
                    | B => exact ⟨by simp [bh]; omega, htc2⟩
            · -- found (`join`)
              obtain ⟨t'', hj, hti, htb, htc2, htc⟩ :=
                join_inv fuel (by omega) ha hb hab ca cb
              refine ⟨t'', by simp [del, hlt, hgt, join, hj], hti, ?_, ?_⟩
              · intro hc
                cases c with
                | B => simp [colorOf] at hc
                | R =>
                  obtain ⟨hba, hbb⟩ := hcr rfl
                  exact ⟨by simp [bh, htb], htc hba hbb⟩
              · intro hc
                cases c with
                | R => simp [colorOf] at hc
                | B => exact ⟨by simp [bh, htb], htc2⟩

/-- Lookup equation for any tree whose in-order list equals `deleteKey k (toList t)`. -/
theorem find_of_toList_deleteKey {t t' : Tree} {k : Int} (ht : isBST t = true)
    (hlist : toList t' = deleteKey k (toList t)) (k2 : Int) :
    find k2 t' = if k = k2 then none else find k2 t := by
  have ht' : isBST t' = true :=
    isBST_of_sorted_toList (by rw [hlist]; exact sorted_deleteKey k (sorted_toList ht))
  rw [find_eq_L_find k2 ht', find_eq_L_find k2 ht, hlist, L_find_deleteKey]

/-- `delete` succeeds on every valid RBT within the fuel bound and preserves `isRBT`, the
sorted-list model `deleteKey`, and `find`. -/
theorem delete_correct (k : Int) {t : Tree} (ht : isRBT t = true) (hf : 2 * size t < fuel) :
    ∃ t', delete k t = some t' ∧
      isRBT t' = true ∧
      toList t' = deleteKey k (toList t) ∧
      ∀ k2, find k2 t' = if k = k2 then none else find k2 t := by
  obtain ⟨hb, hh, hc⟩ := (isRBT_iff t).mp ht
  obtain ⟨t0, hd, hh0, hcr, hcb⟩ := del_inv k fuel hf (by omega) hh hc
  have hc2 : noRedRedChildren t0 = true := by
    cases hcol : colorOf t with
    | R => exact noRedRedChildren_of_noRedRed (hcr hcol).2
    | B => exact (hcb hcol).2
  have hlist0 : toList t0 = deleteKey k (toList t) := toList_del hb hd
  have hlist : toList (blacken t0) = deleteKey k (toList t) := by
    rw [toList_blacken, hlist0]
  have hb' : isBST (blacken t0) = true :=
    isBST_of_sorted_toList (by rw [hlist]; exact sorted_deleteKey k (sorted_toList hb))
  refine ⟨blacken t0, by simp [delete, hd], ?_, hlist, ?_⟩
  · exact (isRBT_iff _).mpr ⟨hb', consistentBlackHeight_blacken hh0, noRedRed_blacken hc2⟩
  · intro k2
    exact find_of_toList_deleteKey hb hlist k2

end RBT.Sf

/-! ## The properties of `SpecSf` on valid inputs -/

namespace RBT.SpecSf
open RBT Color Tree RBT.SpecLib RBT.Sf Etna

theorem eqb_self {α : Type} [DecidableEq α] (a : α) : (a ==? a) = true := by simp [eqb]

theorem prop_InsertValid_valid {t : Tree} (h : isRBT t = true) (k v : Int) :
    prop_InsertValid t k v = some true := by
  simp only [prop_InsertValid, implies, h, isRBT_insert k v h, ite_true]

theorem prop_InsertPost_valid {t : Tree} (h : isRBT t = true) (k k2 v : Int) :
    prop_InsertPost t k k2 v = some true := by
  have hb : isBST t = true := ((isRBT_iff t).mp h).1
  simp only [prop_InsertPost, implies, h, find_insert k v k2 hb, ite_true]
  split <;> exact congrArg some (eqb_self _)

theorem prop_InsertModel_valid {t : Tree} (h : isRBT t = true) (k v : Int) :
    prop_InsertModel t k v = some true := by
  have hb : isBST t = true := ((isRBT_iff t).mp h).1
  simp only [prop_InsertModel, implies, h, toList_insert k v hb, eqb_self, ite_true]

theorem prop_DeleteValid_valid {t : Tree} (h : isRBT t = true) (hf : 2 * Sf.size t < fuel)
    (k : Int) : prop_DeleteValid t k = some true := by
  obtain ⟨t', hd, ht', _, _⟩ := delete_correct k h hf
  simp only [prop_DeleteValid, implies, h, hd, ht', ite_true]

theorem prop_DeletePost_valid {t : Tree} (h : isRBT t = true) (hf : 2 * Sf.size t < fuel)
    (k k2 : Int) : prop_DeletePost t k k2 = some true := by
  obtain ⟨t', hd, _, _, hfind⟩ := delete_correct k h hf
  simp only [prop_DeletePost, implies, h, hd, hfind k2, eqb_self, ite_true]

theorem prop_DeleteModel_valid {t : Tree} (h : isRBT t = true) (hf : 2 * Sf.size t < fuel)
    (k : Int) : prop_DeleteModel t k = some true := by
  obtain ⟨t', hd, _, hlist, _⟩ := delete_correct k h hf
  simp only [prop_DeleteModel, implies, h, hd, hlist, eqb_self, ite_true]

end RBT.SpecSf
