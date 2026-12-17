import EtnaLean.RBT.SpecLib
/-!
# Association lists of the RBT specification

Facts about the list models of `SpecLib.lean` (`deleteKey`, `L_insert`), together with list lookup
(`L_find`) and strict key-order (`sorted`). None of them mentions a tree; `Lib/Tree.lean` and
`Lib/Sf.lean` connect `Tree`, `isBST`, `find`, `insert`, and `delete` to these models.
Proof guide: `rocq-etna/rbt/RbtLib.v`.
-/

namespace RBT.SpecLib

abbrev AList := List (Int × Int)

/-- Lookup of a key in an association list (first match). -/
def L_find (k : Int) : AList → Option Int
  | [] => none
  | (k0, v0) :: l => if k0 = k then some v0 else L_find k l

/-- Strictly ascending keys in an association list. -/
def sorted : AList → Bool
  | [] => true
  | [_] => true
  | (k1, _) :: (k2, v2) :: xs => decide (k1 < k2) && sorted ((k2, v2) :: xs)

/-! ## `deleteKey` -/

theorem deleteKey_nil (k : Int) : deleteKey k [] = [] := rfl

theorem deleteKey_cons (k : Int) (p : Int × Int) (l : AList) :
    deleteKey k (p :: l) = if p.1 = k then deleteKey k l else p :: deleteKey k l := by
  by_cases h : p.1 = k <;> simp [deleteKey, h]

theorem deleteKey_append (k : Int) (a b : AList) :
    deleteKey k (a ++ b) = deleteKey k a ++ deleteKey k b := List.filter_append ..

theorem mem_deleteKey {k : Int} {p : Int × Int} {l : AList} :
    p ∈ deleteKey k l ↔ p ∈ l ∧ p.1 ≠ k := by
  simp [deleteKey]

/-- Deleting a key that does not occur changes nothing. -/
theorem deleteKey_of_forall_ne {k : Int} {l : AList} (h : ∀ p ∈ l, p.1 ≠ k) :
    deleteKey k l = l :=
  List.filter_eq_self.mpr (fun p hp => by simpa using h p hp)

/-! ## `L_find` -/

theorem L_find_nil (k : Int) : L_find k [] = none := rfl

theorem L_find_cons (k k0 v0 : Int) (l : AList) :
    L_find k ((k0, v0) :: l) = if k0 = k then some v0 else L_find k l := by
  rfl

theorem L_find_append (k : Int) (a b : AList) :
    L_find k (a ++ b) = (L_find k a).or (L_find k b) := by
  induction a with
  | nil => simp [L_find_nil]
  | cons p a ih =>
    obtain ⟨k0, v0⟩ := p
    by_cases h : k0 = k <;> simp [L_find_cons, h, ih]

/-- `L_find` is `none` on a list without the key. -/
theorem L_find_eq_none {k : Int} {l : AList} (h : ∀ p ∈ l, p.1 ≠ k) : L_find k l = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k0, v0⟩ := p
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [L_find_cons, h.1, ih h.2]

theorem mem_of_L_find_eq_some {k v : Int} {l : AList} (h : L_find k l = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [L_find_nil] at h
  | cons p l ih =>
    obtain ⟨k0, v0⟩ := p
    by_cases hk : k0 = k
    · subst hk; simp_all [L_find_cons]
    · simp only [L_find_cons, hk, ite_false] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- A key that occurs in the list is found. -/
theorem L_find_isSome_of_mem {k v : Int} {l : AList} (h : (k, v) ∈ l) :
    (L_find k l).isSome = true := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨k0, v0⟩ := p
    by_cases hk : k0 = k
    · simp [L_find_cons, hk]
    · simp only [List.mem_cons, Prod.mk.injEq] at h
      simp only [L_find_cons, hk, ite_false]
      exact ih (h.resolve_left (fun e => hk e.1.symm))

/-- `L_find` is `some` exactly on the keys of the list. -/
theorem L_find_isSome_iff {k : Int} {l : AList} :
    (L_find k l).isSome = true ↔ ∃ v, (k, v) ∈ l := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v, mem_of_L_find_eq_some hv⟩
  · rintro ⟨v, hv⟩
    exact L_find_isSome_of_mem hv

theorem L_find_deleteKey (k k0 : Int) (l : AList) :
    L_find k (deleteKey k0 l) = if k0 = k then none else L_find k l := by
  induction l with
  | nil => simp [deleteKey_nil, L_find_nil]
  | cons p l ih =>
    obtain ⟨k1, v1⟩ := p
    by_cases h1 : k1 = k0
    · subst h1
      by_cases h : k1 = k
      · subst h; simp [deleteKey_cons, ih]
      · simp [deleteKey_cons, L_find_cons, h, ih]
    · simp only [deleteKey_cons, h1, ite_false, L_find_cons, ih]
      by_cases h : k0 = k
      · subst h; simp [h1]
      · simp [h]

/-! ## `L_insert` -/

theorem L_insert_nil (kv : Int × Int) : L_insert kv [] = [kv] := rfl

theorem L_find_L_insert (k k0 v0 : Int) (l : AList) :
    L_find k (L_insert (k0, v0) l) = if k0 = k then some v0 else L_find k l := by
  induction l with
  | nil => simp [L_insert_nil, L_find_cons, L_find_nil]
  | cons p l ih =>
    obtain ⟨k1, v1⟩ := p
    simp only [L_insert]
    by_cases h01 : k0 = k1
    · subst h01; by_cases h : k0 = k <;> simp [L_find_cons, h]
    · by_cases hlt : k0 < k1
      · simp [h01, hlt, L_find_cons]
      · simp only [h01, hlt, ite_false, L_find_cons, ih]
        by_cases h : k0 = k
        · subst h; simp [Ne.symm h01]
        · simp [h]

theorem mem_L_insert {p kv : Int × Int} {l : AList} (h : p ∈ L_insert kv l) : p = kv ∨ p ∈ l := by
  obtain ⟨k0, v0⟩ := kv
  induction l with
  | nil => simp_all [L_insert_nil]
  | cons q l ih =>
    obtain ⟨k1, v1⟩ := q
    simp only [L_insert] at h
    split at h
    · simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · split at h
      · simp_all
      · simp only [List.mem_cons] at h ⊢
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · rcases ih h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

/-! ## `sorted` -/

/-- `sorted` as a proposition: the head's key is below every later key, and the tail is sorted. -/
theorem sorted_cons_iff (p : Int × Int) (l : AList) :
    sorted (p :: l) = true ↔ sorted l = true ∧ ∀ q ∈ l, p.1 < q.1 := by
  induction l generalizing p with
  | nil => simp [sorted]
  | cons q l ih =>
    obtain ⟨k, v⟩ := p
    obtain ⟨k', v'⟩ := q
    simp only [sorted, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hlt, hs, hq⟩
      exact ⟨⟨hs, hq⟩, hlt, fun q hq' => Int.lt_trans hlt (hq q hq')⟩
    · rintro ⟨⟨hs, hq⟩, hlt, _⟩
      exact ⟨hlt, hs, hq⟩

theorem sorted_append_iff (a b : AList) :
    sorted (a ++ b) = true ↔
      sorted a = true ∧ sorted b = true ∧ ∀ p ∈ a, ∀ q ∈ b, p.1 < q.1 := by
  induction a with
  | nil => simp [sorted]
  | cons p a ih =>
    rw [List.cons_append, sorted_cons_iff, sorted_cons_iff, ih]
    constructor
    · rintro ⟨⟨ha, hb, hab⟩, hpb⟩
      refine ⟨⟨ha, fun q hq => hpb q (List.mem_append_left b hq)⟩, hb, ?_⟩
      intro p' hp' q hq
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact hpb q (List.mem_append_right a hq)
      · exact hab p' hp' q hq
    · rintro ⟨⟨ha, hpa⟩, hb, hab⟩
      refine ⟨⟨ha, hb, fun p' hp' => hab p' (List.mem_cons_of_mem _ hp')⟩, ?_⟩
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hpa q hq
      · exact hab p (List.mem_cons_self ..) q hq

theorem sorted_append {a b : AList} (ha : sorted a = true) (hb : sorted b = true)
    (hab : ∀ p ∈ a, ∀ q ∈ b, p.1 < q.1) : sorted (a ++ b) = true :=
  (sorted_append_iff a b).mpr ⟨ha, hb, hab⟩

theorem sorted_L_insert (kv : Int × Int) {l : AList} (hl : sorted l = true) :
    sorted (L_insert kv l) = true := by
  obtain ⟨k0, v0⟩ := kv
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨k1, v1⟩ := q
    rw [sorted_cons_iff] at hl
    simp only [L_insert]
    split
    · subst_vars
      exact (sorted_cons_iff _ _).mpr hl
    · split
      · refine (sorted_cons_iff _ _).mpr ⟨(sorted_cons_iff _ _).mpr hl, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · assumption
        · exact Int.lt_trans (by assumption) (hl.2 q hq)
      · refine (sorted_cons_iff _ _).mpr ⟨ih hl.1, ?_⟩
        intro q hq
        rcases mem_L_insert hq with rfl | hq
        · simp only at *; omega
        · exact hl.2 q hq

theorem sorted_deleteKey (k : Int) {l : AList} (hl : sorted l = true) :
    sorted (deleteKey k l) = true := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [sorted_cons_iff] at hl
    rw [deleteKey_cons]
    split
    · exact ih hl.1
    · exact (sorted_cons_iff _ _).mpr ⟨ih hl.1, fun q hq => hl.2 q (mem_deleteKey.mp hq).1⟩

/-- Two sorted association lists with the same lookups are equal. -/
theorem eq_of_sorted_of_L_find_eq {l1 l2 : AList} (h1 : sorted l1 = true) (h2 : sorted l2 = true)
    (h : ∀ k, L_find k l1 = L_find k l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons p l2 =>
      obtain ⟨k2, v2⟩ := p
      have := h k2
      simp [L_find_nil, L_find_cons] at this
  | cons p l1 ih =>
    obtain ⟨k1, v1⟩ := p
    cases l2 with
    | nil =>
      have := h k1
      simp [L_find_nil, L_find_cons] at this
    | cons p l2 =>
      obtain ⟨k2, v2⟩ := p
      rw [sorted_cons_iff] at h1 h2
      have none1 : ∀ k, k ≤ k1 → L_find k l1 = none := fun k hk =>
        L_find_eq_none (fun q hq => by have := h1.2 q hq; simp only at this; omega)
      have none2 : ∀ k, k ≤ k2 → L_find k l2 = none := fun k hk =>
        L_find_eq_none (fun q hq => by have := h2.2 q hq; simp only at this; omega)
      have hk1 := h k1
      have hk2 := h k2
      simp only [L_find_cons, ite_true] at hk1 hk2
      by_cases hlt : k1 < k2
      · simp only [show k2 ≠ k1 by omega, ite_false, none2 k1 (by omega)] at hk1
        simp at hk1
      by_cases hgt : k2 < k1
      · simp only [show k1 ≠ k2 by omega, ite_false, none1 k2 (by omega)] at hk2
        simp at hk2
      have hk : k1 = k2 := by omega
      subst hk
      simp only [ite_true, Option.some.injEq] at hk1
      subst hk1
      congr 1
      apply ih h1.1 h2.1
      intro k
      by_cases hk : k1 = k
      · subst hk; rw [none1 k1 (Int.le_refl _), none2 k1 (Int.le_refl _)]
      · have := h k
        simpa [L_find_cons, hk] using this

end RBT.SpecLib
