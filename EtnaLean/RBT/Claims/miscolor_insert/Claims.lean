import EtnaLean.RBT.Claims.miscolor_insert.Pred
import EtnaLean.RBT.Lib.Tree
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/miscolor_insert: bug soundness, fix correctness, and fix soundness

S = `insert x.k x.v x.t`. The mutant `Sb_miscolor_insert.ins` builds a black leaf `T B E k v E`
instead of a red leaf `T R E k v E` at the `E` base case.
b = `member`: the input tree `x.t` is non-empty and does not contain `x.k`.

All three claims (BS, FC, FS) are proved as stated, and `fix_changes_output` shows `¬ member` is
an exact footprint on valid inputs. Neither BS nor FS uses `RBT.Lib.Sf`'s correctness theorems;
only `RBT.SpecLib` (`Tree.lean`) is needed for BS and FS.
-/

namespace RBT.Claims.miscolor_insert
open RBT Color Tree RBT.SpecLib Etna

/-! ## Bridging `Sb_miscolor_insert` and `Sf` helpers -/

theorem sb_blacken_eq (t : Tree) : Sb_miscolor_insert.blacken t = Sf.blacken t := by
  cases t <;> rfl

theorem sb_balance_eq (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    Sb_miscolor_insert.balance c l k v r = Sf.balance c l k v r := by
  unfold Sb_miscolor_insert.balance Sf.balance
  split <;> split <;> first | rfl | grind

/-! ## Bug soundness (BS) — uses only `SpecLib`, no `Sf` correctness -/

theorem consistentBlackHeight_blacken_eq (t : Tree) :
    consistentBlackHeight (Sb_miscolor_insert.blacken t) = consistentBlackHeight t := by
  cases t <;> rfl

/-- When both children satisfy `noRedRed`, none of `balance`'s rebalancing arms fire. -/
theorem sb_balance_eq_T_of_noRedRed {c : Color} {l : Tree} {k v : Int} {r : Tree}
    (hl : noRedRed l = true) (hr : noRedRed r = true) :
    Sb_miscolor_insert.balance c l k v r = T c l k v r := by
  unfold Sb_miscolor_insert.balance
  split
  · simp [noRedRed, blackRoot] at hl
  · simp [noRedRed, blackRoot] at hl
  · simp [noRedRed, blackRoot] at hr
  · simp [noRedRed, blackRoot] at hr
  · rfl

/-- Inserting a black leaf into a `noRedRed` tree preserves `noRedRed` and `blackRoot`, so
`balance` never rebalances during `Sb_miscolor_insert.ins`. -/
theorem sb_ins_preserves_noRedRed_and_blackRoot (k v : Int) {t : Tree} (h : noRedRed t = true) :
    noRedRed (Sb_miscolor_insert.ins k v t) = true ∧
      (blackRoot t = true → blackRoot (Sb_miscolor_insert.ins k v t) = true) := by
  induction t with
  | E =>
    simp [Sb_miscolor_insert.ins, noRedRed, blackRoot]
  | T c a y vy b iha ihb =>
    obtain ⟨ha, hb, hcr⟩ := (noRedRed_T_iff c a y vy b).mp h
    obtain ⟨hna, hba⟩ := iha ha
    obtain ⟨hnb, hbb⟩ := ihb hb
    simp only [Sb_miscolor_insert.ins]
    split
    · rw [sb_balance_eq_T_of_noRedRed hna hb]
      refine ⟨(noRedRed_T_iff c _ y vy b).mpr ⟨hna, hb, fun hc => ?_⟩, ?_⟩
      · obtain ⟨hba0, hbb0⟩ := hcr hc
        exact ⟨hba hba0, hbb0⟩
      · cases c <;> simp [blackRoot]
    · split
      · rw [sb_balance_eq_T_of_noRedRed ha hnb]
        refine ⟨(noRedRed_T_iff c a y vy _).mpr ⟨ha, hnb, fun hc => ?_⟩, ?_⟩
        · obtain ⟨hba0, hbb0⟩ := hcr hc
          exact ⟨hba0, hbb hbb0⟩
        · cases c <;> simp [blackRoot]
      · refine ⟨(noRedRed_T_iff c a y v b).mpr ⟨ha, hb, hcr⟩, ?_⟩
        cases c <;> simp [blackRoot]

/-- Inserting an absent key into a non-empty `noRedRed` tree with consistent black height always
breaks `consistentBlackHeight`. -/
theorem sb_ins_breaks_cbh (k v : Int) {t : Tree}
    (hne : nonEmpty t = true) (hka : keyAbsent k t = true)
    (hrr : noRedRed t = true) (hcbh : consistentBlackHeight t = true) :
    consistentBlackHeight (Sb_miscolor_insert.ins k v t) = false := by
  induction t with
  | E => simp [nonEmpty] at hne
  | T c a y vy b iha ihb =>
    simp only [keyAbsent, every, Bool.and_eq_true, decide_eq_true_eq] at hka
    obtain ⟨⟨hyk, hkaa⟩, hkab⟩ := hka
    obtain ⟨ha_rr, hb_rr, _⟩ := (noRedRed_T_iff c a y vy b).mp hrr
    obtain ⟨ha_cbh, hb_cbh, hbh⟩ := (consistentBlackHeight_T_iff c a y vy b).mp hcbh
    have hna := (sb_ins_preserves_noRedRed_and_blackRoot k v ha_rr).1
    have hnb := (sb_ins_preserves_noRedRed_and_blackRoot k v hb_rr).1
    simp only [Sb_miscolor_insert.ins]
    by_cases hlt : k < y
    · simp only [hlt, ite_true, sb_balance_eq_T_of_noRedRed hna hb_rr]
      rw [Bool.eq_false_iff]
      intro hok
      obtain ⟨ha', _, hbh'⟩ := (consistentBlackHeight_T_iff c _ y vy b).mp hok
      cases a with
      | E =>
        simp [Sb_miscolor_insert.ins, bh] at hbh hbh'
        omega
      | T ca a1 ak av a2 =>
        have hfalse := iha rfl hkaa ha_rr ha_cbh
        rw [hfalse] at ha'
        cases ha'
    · by_cases hgt : y < k
      · simp only [hlt, hgt, ite_false, ite_true, sb_balance_eq_T_of_noRedRed ha_rr hnb]
        rw [Bool.eq_false_iff]
        intro hok
        obtain ⟨_, hb', hbh'⟩ := (consistentBlackHeight_T_iff c a y vy _).mp hok
        cases b with
        | E =>
          simp [Sb_miscolor_insert.ins, bh] at hbh hbh'
          omega
        | T cb b1 bk bv b2 =>
          have hfalse := ihb rfl hkab hb_rr hb_cbh
          rw [hfalse] at hb'
          cases hb'
      · exact absurd (by omega) hyk

/-- **BS**: on a valid RBT that is non-empty and does not contain `k`, `prop_InsertValid` fails
on `Sb_miscolor_insert`. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨hne, hka⟩ := hm
  obtain ⟨_, hcbh, hrr⟩ := (isRBT_iff x.t).mp hv
  have hfalse : consistentBlackHeight (Sb_miscolor_insert.insert x.k x.v x.t) = false := by
    rw [Sb_miscolor_insert.insert, consistentBlackHeight_blacken_eq]
    exact sb_ins_breaks_cbh x.k x.v hne hka hrr hcbh
  intro hp
  apply hp
  rw [SpecSb_miscolor_insert.prop_InsertValid, implies, hv]
  simp [isRBT, hfalse]

/-! ## Fix soundness (FS) — uses only `SpecLib`, no `Sf` correctness -/

theorem exists_mem_of_keyAbsent_false {k : Int} {t : Tree} (h : keyAbsent k t = false) :
    ∃ kv ∈ toList t, kv.1 = k := by
  induction t with
  | E => simp [keyAbsent, every] at h
  | T c l y vy r ihl ihr =>
    simp only [keyAbsent, every, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Decidable.not_not] at h
    simp only [toList, List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons]
    rcases h with (rfl | hl) | hr
    · exact ⟨(y, vy), Or.inr (Or.inl rfl), rfl⟩
    · obtain ⟨kv, hkv, hk⟩ := ihl hl
      exact ⟨kv, Or.inl hkv, hk⟩
    · obtain ⟨kv, hkv, hk⟩ := ihr hr
      exact ⟨kv, Or.inr (Or.inr hkv), hk⟩

/-- When `k` already occurs in a BST `t`, `Sb_miscolor_insert.ins` never reaches `E` and agrees
with `Sf.ins`. -/
theorem sb_ins_eq_sf_ins_of_mem (k v : Int) {t : Tree} (hb : isBST t = true)
    (hmem : ∃ kv ∈ toList t, kv.1 = k) :
    Sb_miscolor_insert.ins k v t = Sf.ins k v t := by
  induction t with
  | E =>
    obtain ⟨kv, hkv, _⟩ := hmem
    simp [toList] at hkv
  | T c l y vy r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff c l y vy r).mp hb
    obtain ⟨kv, hkv, rfl⟩ := hmem
    simp only [toList, List.append_assoc, List.singleton_append, List.mem_append,
      List.mem_cons] at hkv
    simp only [Sb_miscolor_insert.ins, Sf.ins]
    by_cases hlt : kv.1 < y
    · have hml : kv ∈ toList l := by
        rcases hkv with h | rfl | h
        · exact h
        · omega
        · have := hrk kv h; omega
      simp only [hlt, ite_true, sb_balance_eq, ihl hl ⟨kv, hml, rfl⟩]
    · by_cases hgt : y < kv.1
      · have hmr : kv ∈ toList r := by
          rcases hkv with h | rfl | h
          · have := hlk kv h; omega
          · omega
          · exact h
        simp only [hlt, hgt, ite_false, ite_true, sb_balance_eq, ihr hr ⟨kv, hmr, rfl⟩]
      · simp [hlt, hgt]

/-- **FS**: on a valid RBT outside `b` (either empty or already containing `k`), `Sb_miscolor_insert`
and `Sf` return the exact same tree. -/
theorem fix_soundness (x : Input) (hv : Valid x) (hm : member x = false) :
    Sb_miscolor_insert.insert x.k x.v x.t = Sf.insert x.k x.v x.t := by
  cases ht : x.t with
  | E => rfl
  | T c l y vy r =>
    have hka : keyAbsent x.k x.t = false := by
      simpa [member, ht, nonEmpty] using hm
    have hmem : ∃ kv ∈ toList x.t, kv.1 = x.k := exists_mem_of_keyAbsent_false hka
    have hbst : isBST x.t = true := ((isRBT_iff x.t).mp hv).1
    rw [Sb_miscolor_insert.insert, Sf.insert, sb_blacken_eq, ← ht,
      sb_ins_eq_sf_ins_of_mem x.k x.v hbst hmem]

/-! ## Fix correctness (FC) and exact footprint -/

/-- **FC**: `prop_InsertValid` holds on `Sf` at every valid input (`member x = true` is unused). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true) : Pf x := by
  simp [Pf, Holds, SpecSf.prop_InsertValid_valid hv]

/-- Exact footprint (`r = ¬ member`): on every valid RBT in `b`, `Sb` and `Sf` produce different
trees (combined with `fix_soundness`, the fix changes outputs on valid inputs iff `member x`). -/
theorem fix_changes_output (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_miscolor_insert.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t := by
  intro heq
  apply bug_soundness x hv hm
  have hf := fix_correctness x hv hm
  simpa [P, Pf, Holds, SpecSb_miscolor_insert.prop_InsertValid, SpecSf.prop_InsertValid, heq]
    using hf

end RBT.Claims.miscolor_insert
