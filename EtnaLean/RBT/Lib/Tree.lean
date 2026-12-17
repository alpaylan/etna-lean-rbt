import EtnaLean.RBT.Lib.AList
/-!
# Trees of the RBT specification: keys, bindings, and the RBT invariants

Facts about `every`, `isBST`, `toList`, `blackRoot`, `noRedRed`, `blackHeightGo`,
`consistentBlackHeight`, and `isRBT` of `SpecLib.lean`, for any tree (no code under test).
Proof guide: `rocq-etna/rbt/RbtLib.v`.
-/

namespace RBT.SpecLib
open RBT Color Tree

/-! ## `every` and `toList` -/

theorem toList_E : toList E = [] := rfl

theorem toList_T (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    toList (T c l k v r) = toList l ++ [(k, v)] ++ toList r := rfl

/-- `every p t = true` holds iff `p` holds of every key in `toList t`. -/
theorem every_eq_true (p : Int → Bool) (t : Tree) :
    every p t = true ↔ ∀ kv ∈ toList t, p kv.1 = true := by
  induction t with
  | E => simp [every, toList]
  | T c l k v r ihl ihr =>
    simp only [every, Bool.and_eq_true, ihl, ihr, toList, List.append_assoc, List.singleton_append,
      List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨⟨hk, hl⟩, hr⟩ kv (h | rfl | h)
      · exact hl kv h
      · exact hk
      · exact hr kv h
    · intro h
      refine ⟨⟨h (k, v) (Or.inr (Or.inl rfl)), ?_⟩, ?_⟩
      · intro kv hkv; exact h kv (Or.inl hkv)
      · intro kv hkv; exact h kv (Or.inr (Or.inr hkv))

theorem every_of_toList_eq (p : Int → Bool) {t u : Tree} (h : toList t = toList u) :
    every p t = every p u := by
  apply Bool.eq_iff_iff.mpr
  rw [every_eq_true, every_eq_true, h]

/-! ## `isBST` -/

theorem isBST_E : isBST E = true := rfl

/-- The BST invariant at a node, as a proposition over `toList`. -/
theorem isBST_T_iff (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    isBST (T c l k v r) = true ↔
      isBST l = true ∧ isBST r = true ∧
        (∀ kv ∈ toList l, kv.1 < k) ∧ (∀ kv ∈ toList r, k < kv.1) := by
  simp only [isBST, Bool.and_eq_true, every_eq_true, decide_eq_true_eq]
  grind

/-- The in-order bindings of a BST are strictly sorted by key. -/
theorem sorted_toList {t : Tree} (h : isBST t = true) : sorted (toList t) = true := by
  induction t with
  | E => rfl
  | T c l k v r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff c l k v r).mp h
    simp only [toList, List.append_assoc, List.singleton_append]
    apply sorted_append (ihl hl)
    · exact (sorted_cons_iff _ _).mpr ⟨ihr hr, fun q hq => hrk q hq⟩
    · intro p hp q hq
      have hpk := hlk p hp
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hpk
      · exact Int.lt_trans hpk (hrk q hq)

/-- A tree whose in-order bindings are strictly sorted is a BST. -/
theorem isBST_of_sorted_toList {t : Tree} (h : sorted (toList t) = true) : isBST t = true := by
  induction t with
  | E => rfl
  | T c l k v r ihl ihr =>
    simp only [toList, List.append_assoc, List.singleton_append] at h
    obtain ⟨hl, hkr, hlr⟩ := (sorted_append_iff _ _).mp h
    obtain ⟨hr, hrk⟩ := (sorted_cons_iff _ _).mp hkr
    exact (isBST_T_iff c l k v r).mpr
      ⟨ihl hl, ihr hr, fun p hp => hlr p hp (k, v) (List.mem_cons_self ..), fun q hq => hrk q hq⟩

/-- A tree is a BST iff its in-order list is strictly sorted. -/
theorem isBST_iff_sorted_toList (t : Tree) : isBST t = true ↔ sorted (toList t) = true :=
  ⟨sorted_toList, isBST_of_sorted_toList⟩

theorem isBST_of_toList_eq {t u : Tree} (h : toList t = toList u) :
    isBST t = true ↔ isBST u = true := by
  rw [isBST_iff_sorted_toList, isBST_iff_sorted_toList, h]

/-! ## Color and red-red invariant (`blackRoot`, `noRedRed`) -/

/-- Root color of a tree (leaves are black). -/
def colorOf : Tree → Color
  | E => B
  | T c _ _ _ _ => c

theorem blackRoot_iff_colorOf (t : Tree) : blackRoot t = true ↔ colorOf t = B := by
  cases t with
  | E => simp [blackRoot, colorOf]
  | T c l k v r => cases c <;> simp [blackRoot, colorOf]

theorem noRedRed_E : noRedRed E = true := rfl

theorem noRedRed_T_B (l : Tree) (k v : Int) (r : Tree) :
    noRedRed (T B l k v r) = true ↔ noRedRed l = true ∧ noRedRed r = true := by
  simp [noRedRed]

theorem noRedRed_T_R (l : Tree) (k v : Int) (r : Tree) :
    noRedRed (T R l k v r) = true ↔
      blackRoot l = true ∧ blackRoot r = true ∧ noRedRed l = true ∧ noRedRed r = true := by
  simp [noRedRed, and_assoc]

theorem noRedRed_T_iff (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    noRedRed (T c l k v r) = true ↔
      noRedRed l = true ∧ noRedRed r = true ∧ (c = R → blackRoot l = true ∧ blackRoot r = true) := by
  cases c with
  | B => simp [noRedRed]
  | R => simp only [noRedRed_T_R, true_implies]; grind

/-- Both children satisfy `noRedRed` (the root itself may be red with a red child). -/
def noRedRedChildren : Tree → Bool
  | E => true
  | T _ l _ _ r => noRedRed l && noRedRed r

theorem noRedRedChildren_of_noRedRed {t : Tree} (h : noRedRed t = true) :
    noRedRedChildren t = true := by
  cases t with
  | E => rfl
  | T c l k v r =>
    obtain ⟨hl, hr, _⟩ := (noRedRed_T_iff c l k v r).mp h
    simp [noRedRedChildren, hl, hr]

theorem noRedRed_of_blackRoot_of_noRedRedChildren {t : Tree}
    (hb : blackRoot t = true) (hc : noRedRedChildren t = true) : noRedRed t = true := by
  cases t with
  | E => rfl
  | T c l k v r =>
    cases c with
    | R => simp [blackRoot] at hb
    | B => simpa [noRedRedChildren, noRedRed] using hc

/-! ## Black height (`bh`, `blackHeightGo`, `consistentBlackHeight`) -/

/-- Number of black nodes on the leftmost path (not counting the empty leaf). -/
def bh : Tree → Nat
  | E => 0
  | T B l _ _ _ => bh l + 1
  | T R l _ _ _ => bh l

/-- `blackHeightGo` always reports `bh t + 1` in its second component. -/
theorem blackHeightGo_snd (t : Tree) : (blackHeightGo t).2 = (bh t : Int) + 1 := by
  induction t with
  | E => rfl
  | T c l k v r ihl _ =>
    cases c <;> simp only [blackHeightGo, bh, isBlack] <;> omega

theorem consistentBlackHeight_E : consistentBlackHeight E = true := rfl

theorem consistentBlackHeight_T_iff (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    consistentBlackHeight (T c l k v r) = true ↔
      consistentBlackHeight l = true ∧ consistentBlackHeight r = true ∧ bh l = bh r := by
  have hl := blackHeightGo_snd l
  have hr := blackHeightGo_snd r
  simp only [consistentBlackHeight, blackHeightGo, Bool.and_eq_true, decide_eq_true_eq]
  rw [hl, hr]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, by omega⟩

/-! ## `isRBT` decomposition -/

/-- `isRBT` decomposes into BST order, consistent black height, and no red-red violation. -/
theorem isRBT_iff (t : Tree) :
    isRBT t = true ↔
      isBST t = true ∧ consistentBlackHeight t = true ∧ noRedRed t = true := by
  simp only [isRBT, Bool.and_eq_true, and_assoc]

end RBT.SpecLib
