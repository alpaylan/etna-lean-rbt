import EtnaLean.RBT.Claims.no_balance_insert_1.Pred
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/no_balance_insert_1: bug soundness, fix correctness and fix soundness

S = `insert x.k x.v x.t`. The mutant `Sb_no_balance_insert_1.ins` omits `balance` on the left
recursive branch (`if x < y then T rb (ins x vx a) y vy b`) while keeping `balance` on the right
branch. b = `member`: `pathTriggers x.k x.t`, which detects a BST search path for `k` ending at
`E` with a `(B, left) (R, left|right) ((B, right) (R, left|right))* E` suffix.

All three claims (BS, FC, FS) are proved as stated. Neither BS nor FS uses `RBT.Lib.Sf`'s
correctness theorems for `Sf` (only `RBT.Lib.Tree`'s `SpecLib` lemmas); FC uses
`SpecSf.prop_InsertValid_valid`. We also prove `fix_changes_output`, showing `r = ¬member` is an
exact footprint on valid inputs.
-/

namespace RBT.Claims.no_balance_insert_1
open RBT Color Tree RBT.SpecLib Etna

/-! ## Bridging lemmas and shared helpers -/

/-- The mutant's `blacken` is identical to `Sf.blacken`. -/
theorem sb_blacken_eq (t : Tree) : Sb_no_balance_insert_1.blacken t = Sf.blacken t := by
  cases t <;> rfl

/-- The mutant's `balance` is identical to `Sf.balance`. -/
theorem sb_balance_eq (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    Sb_no_balance_insert_1.balance c l k v r = Sf.balance c l k v r := by
  unfold Sb_no_balance_insert_1.balance Sf.balance
  split <;> grind

/-- Root is red. -/
def isRed : Tree → Bool
  | T R _ _ _ _ => true
  | _ => false

theorem isRed_eq_false_of_blackRoot {t : Tree} (h : blackRoot t = true) : isRed t = false := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> simp_all [blackRoot, isRed]

/-- Red-red violation at the root (the shape `Sf.balance B` repairs). -/
def rr : Tree → Bool
  | T R (T R _ _ _ _) _ _ _ => true
  | T R _ _ _ (T R _ _ _ _) => true
  | _ => false

theorem rr_T_R_iff (l : Tree) (y vy : Int) (r : Tree) :
    rr (T R l y vy r) = true ↔ isRed l = true ∨ isRed r = true := by
  cases l with
  | E =>
    cases r with
    | E => simp [rr, isRed]
    | T cr _ _ _ _ => cases cr <;> simp [rr, isRed]
  | T cl _ _ _ _ =>
    cases cl with
    | R => simp [rr, isRed]
    | B =>
      cases r with
      | E => simp [rr, isRed]
      | T cr _ _ _ _ => cases cr <;> simp [rr, isRed]

theorem not_noRedRed_of_rr {t : Tree} (h : rr t = true) : noRedRed t ≠ true := by
  cases t with
  | E => simp [rr] at h
  | T c l k v r =>
    cases c with
    | B => simp [rr] at h
    | R =>
      intro hnr
      obtain ⟨hbl, hbr, _, _⟩ := (noRedRed_T_R l k v r).mp hnr
      rw [rr_T_R_iff, isRed_eq_false_of_blackRoot hbl, isRed_eq_false_of_blackRoot hbr] at h
      simp at h

/-! ## Bug soundness -/

/-- A black node whose left child has a root red-red violation, somewhere in the tree.
The mutant never repairs such a violation on the way back up or in `blacken`. -/
def Bad : Tree → Prop
  | E => False
  | T c a _ _ b => (c = B ∧ rr a = true) ∨ Bad a ∨ Bad b

theorem Bad_not_noRedRed {t : Tree} (h : Bad t) : noRedRed t ≠ true := by
  induction t with
  | E => exact h.elim
  | T c l k v r ihl ihr =>
    intro hnr
    obtain ⟨hl, hr, _⟩ := (noRedRed_T_iff c l k v r).mp hnr
    rcases h with ⟨_, hrr⟩ | h | h
    · exact not_noRedRed_of_rr hrr hl
    · exact ihl h hl
    · exact ihr h hr

theorem Bad_blacken {t : Tree} (h : Bad t) : Bad (Sf.blacken t) := by
  cases t with
  | E => exact h.elim
  | T c l k v r =>
    rcases h with ⟨_, hrr⟩ | hl | hr
    · exact Or.inl ⟨rfl, hrr⟩
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr hr)

theorem Bad_balance_right {c : Color} {l : Tree} {k v : Int} {r : Tree} (h : Bad r) :
    Bad (Sf.balance c l k v r) := by
  unfold Sf.balance
  split
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · simp only [Bad, reduceCtorEq, false_and, false_or] at h
    rcases h with (hb | hc) | hd
    · exact Or.inr (Or.inl (Or.inr (Or.inr hb)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hd)))
  · simp only [Bad, reduceCtorEq, false_and, false_or] at h
    rcases h with hb | (hc | hd)
    · exact Or.inr (Or.inl (Or.inr (Or.inr hb)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hd)))
  · exact Or.inr (Or.inr h)

theorem balance_B_isRed_of_rr {l : Tree} {k v : Int} {r : Tree} (hr : rr r = true) :
    isRed (Sf.balance B l k v r) = true := by
  unfold Sf.balance
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · next _ _ _ tr _ _ _ _ _ _ _ h3 h4 =>
    cases tr with
    | E => simp [rr] at hr
    | T cr r1 rk rv r2 =>
      cases cr with
      | B => simp [rr] at hr
      | R =>
        cases r1 with
        | T c1 b y vy c =>
          cases c1 with
          | R => exact absurd rfl (h3 b y vy c rk rv r2 rfl)
          | B =>
            cases r2 with
            | E => simp [rr] at hr
            | T c2 c' z vz d =>
              cases c2 with
              | R => exact absurd rfl (h4 (T B b y vy c) rk rv c' z vz d rfl)
              | B => simp [rr] at hr
        | E =>
          cases r2 with
          | E => simp [rr] at hr
          | T c2 c' z vz d =>
            cases c2 with
            | R => exact absurd rfl (h4 E rk rv c' z vz d rfl)
            | B => simp [rr] at hr

/-- Along any `(B, right) (R, left|right)` chain down to `E`, `Sb.ins` returns a red root
(no invariant on `t` needed). -/
theorem endsInBlackRightRedChain_isRed {k v : Int} {t : Tree}
    (h : endsInBlackRightRedChain k t = true) :
    isRed (Sb_no_balance_insert_1.ins k v t) = true := by
  match t with
  | E => rfl
  | T B l y vy (T R rl ry rvy rr') =>
    simp only [endsInBlackRightRedChain] at h
    split at h
    · next hlt =>
      have hnotlt : ¬ k < y := by omega
      simp only [Sb_no_balance_insert_1.ins, hnotlt, hlt, ite_false, ite_true, sb_balance_eq]
      split at h
      · next hlt' =>
        simp only [hlt', ite_true]
        exact balance_B_isRed_of_rr
          ((rr_T_R_iff _ _ _ _).mpr (Or.inl (endsInBlackRightRedChain_isRed h)))
      · split at h
        · next hnotlt' hgt' =>
          simp only [hnotlt', hgt', ite_false, ite_true, Sf.balance]
          exact balance_B_isRed_of_rr
            ((rr_T_R_iff _ _ _ _).mpr (Or.inr (endsInBlackRightRedChain_isRed h)))
        · simp at h
    · simp at h
  | T R _ _ _ _ | T B _ _ _ E | T B _ _ _ (T B _ _ _ _) =>
    simp [endsInBlackRightRedChain] at h

/-- At a triggering black node, `Sb.ins` leaves an unrepaired `Bad` violation. -/
theorem triggersAtNode_Bad {k v : Int} {t : Tree} (h : triggersAtNode k t = true) :
    Bad (Sb_no_balance_insert_1.ins k v t) := by
  match t with
  | T B (T R ll ly lvy lr) y vy r =>
    simp only [triggersAtNode] at h
    split at h
    · next hlt =>
      simp only [Sb_no_balance_insert_1.ins, hlt, ite_true]
      split at h
      · next hlt' =>
        simp only [hlt', ite_true]
        exact Or.inl ⟨rfl, (rr_T_R_iff _ _ _ _).mpr (Or.inl (endsInBlackRightRedChain_isRed h))⟩
      · split at h
        · next hnotlt' hgt' =>
          simp only [hnotlt', hgt', ite_false, ite_true, sb_balance_eq, Sf.balance]
          exact Or.inl ⟨rfl, (rr_T_R_iff _ _ _ _).mpr (Or.inr (endsInBlackRightRedChain_isRed h))⟩
        · simp at h
    · simp at h
  | E | T R _ _ _ _ | T B E _ _ _ | T B (T B _ _ _ _) _ _ _ =>
    simp [triggersAtNode] at h

/-- If any node along the search path triggers, `Sb.ins` preserves `Bad` all the way to the root. -/
theorem pathTriggers_Bad {k v : Int} {t : Tree} (h : pathTriggers k t = true) :
    Bad (Sb_no_balance_insert_1.ins k v t) := by
  induction t with
  | E => simp [pathTriggers] at h
  | T c l y vy r ihl ihr =>
    simp only [pathTriggers, Bool.or_eq_true] at h
    rcases h with htrig | hrec
    · exact triggersAtNode_Bad htrig
    · simp only [Sb_no_balance_insert_1.ins]
      split at hrec
      · next hlt =>
        simp only [hlt, ite_true]
        exact Or.inr (Or.inl (ihl hrec))
      · split at hrec
        · next hnotlt hgt =>
          simp only [hnotlt, hgt, ite_false, ite_true, sb_balance_eq]
          exact Bad_balance_right (ihr hrec)
        · simp at hrec

theorem sb_prop_InsertValid_fails {x : Input} (hv : Valid x) (hm : member x = true) :
    SpecSb_no_balance_insert_1.prop_InsertValid x.t x.k x.v = some false := by
  have hbad : Bad (Sb_no_balance_insert_1.insert x.k x.v x.t) := by
    rw [Sb_no_balance_insert_1.insert, sb_blacken_eq]
    exact Bad_blacken (pathTriggers_Bad hm)
  have hnr : noRedRed (Sb_no_balance_insert_1.insert x.k x.v x.t) = false := by
    cases h : noRedRed (Sb_no_balance_insert_1.insert x.k x.v x.t) with
    | false => rfl
    | true => exact absurd h (Bad_not_noRedRed hbad)
  simp only [SpecSb_no_balance_insert_1.prop_InsertValid, implies,
    show isRBT x.t = true from hv, ite_true]
  simp only [isRBT, hnr, Bool.and_false]

/-- **BS**: on any valid RBT satisfying `member`, `prop_InsertValid` fails on the buggy code. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x :=
  fun hp => hp (sb_prop_InsertValid_fails hv hm)

/-! ## Fix correctness -/

/-- **FC**: `prop_InsertValid` holds on the correct code at every valid input (`member` unused). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true) : Pf x := by
  simp [Pf, Holds, SpecSf.prop_InsertValid_valid hv]

/-! ## Fix soundness -/

theorem balance_eq_T_of_not_rr {c : Color} {l : Tree} {k v : Int} {r : Tree}
    (hl : rr l = false) (hr : rr r = false) :
    Sf.balance c l k v r = T c l k v r := by
  unfold Sf.balance
  split <;> simp_all [rr]

theorem not_rr_of_noRedRed {t : Tree} (h : noRedRed t = true) : rr t = false := by
  cases hr : rr t with
  | false => rfl
  | true => exact absurd h (not_noRedRed_of_rr hr)

theorem not_rr_balance_B (l : Tree) (k v : Int) (r : Tree) :
    rr (Sf.balance B l k v r) = false := by
  unfold Sf.balance
  split <;> rfl

theorem rr_of_isRed_balance_B {l : Tree} {k v : Int} {r : Tree}
    (hl : rr l = false) (hred : isRed (Sf.balance B l k v r) = true) :
    rr r = true := by
  unfold Sf.balance at hred
  split at hred <;> simp_all [rr, isRed]

theorem not_rr_sb_ins_of_blackRoot (k v : Int) {t : Tree} (hb : blackRoot t = true) :
    rr (Sb_no_balance_insert_1.ins k v t) = false := by
  cases t with
  | E => rfl
  | T c l y vy r =>
    cases c with
    | R => simp [blackRoot] at hb
    | B =>
      simp only [Sb_no_balance_insert_1.ins]
      split
      · rfl
      · split
        · rw [sb_balance_eq]; exact not_rr_balance_B _ _ _ _
        · rfl

theorem rr_sb_ins_red {k v : Int} {l : Tree} {y vy : Int} {r : Tree}
    (h : noRedRed (T R l y vy r) = true)
    (hrr : rr (Sb_no_balance_insert_1.ins k v (T R l y vy r)) = true) :
    (k < y ∧ isRed (Sb_no_balance_insert_1.ins k v l) = true) ∨
      (¬ k < y ∧ y < k ∧ isRed (Sb_no_balance_insert_1.ins k v r) = true) := by
  obtain ⟨hbl, hbr, _, _⟩ := (noRedRed_T_R l y vy r).mp h
  have hnl := isRed_eq_false_of_blackRoot hbl
  have hnr := isRed_eq_false_of_blackRoot hbr
  simp only [Sb_no_balance_insert_1.ins] at hrr
  split at hrr
  · next hlt =>
    rw [rr_T_R_iff, hnr] at hrr
    exact Or.inl ⟨hlt, by simpa using hrr⟩
  · split at hrr
    · next hnotlt hgt =>
      rw [sb_balance_eq] at hrr
      simp only [Sf.balance, rr_T_R_iff, hnl, Bool.false_eq_true, false_or] at hrr
      exact Or.inr ⟨hnotlt, hgt, hrr⟩
    · rw [rr_T_R_iff, hnl, hnr] at hrr
      simp at hrr

/-- Converse of `endsInBlackRightRedChain_isRed` on a black-rooted `noRedRed` tree:
`Sb.ins` returns a red root only when the search path is a `(B, right) (R, left|right)` chain to `E`. -/
theorem endsInBlackRightRedChain_of_isRed_sb_ins {k v : Int} {t : Tree}
    (hnr : noRedRed t = true) (hb : blackRoot t = true)
    (hred : isRed (Sb_no_balance_insert_1.ins k v t) = true) :
    endsInBlackRightRedChain k t = true := by
  match t with
  | E => rfl
  | T R _ _ _ _ => simp [blackRoot] at hb
  | T B l y vy r =>
    obtain ⟨hl, hr⟩ := (noRedRed_T_B l y vy r).mp hnr
    simp only [Sb_no_balance_insert_1.ins] at hred
    split at hred
    · simp [isRed] at hred
    · split at hred
      · next _ hgt =>
        rw [sb_balance_eq] at hred
        have hrr := rr_of_isRed_balance_B (not_rr_of_noRedRed hl) hred
        cases r with
        | E =>
          have := not_rr_sb_ins_of_blackRoot k v (t := E) rfl
          simp [this] at hrr
        | T cr rl ry rvy rr' =>
          cases cr with
          | B =>
            have := not_rr_sb_ins_of_blackRoot k v (t := T B rl ry rvy rr') rfl
            simp [this] at hrr
          | R =>
            obtain ⟨hbrl, hbrr, hrl, hrr'⟩ := (noRedRed_T_R rl ry rvy rr').mp hr
            simp only [endsInBlackRightRedChain, hgt, ite_true]
            rcases rr_sb_ins_red hr hrr with ⟨hlt', hred'⟩ | ⟨hnotlt', hgt', hred'⟩
            · simp only [hlt', ite_true]
              exact endsInBlackRightRedChain_of_isRed_sb_ins hrl hbrl hred'
            · simp only [hnotlt', hgt', ite_false, ite_true]
              exact endsInBlackRightRedChain_of_isRed_sb_ins hrr' hbrr hred'
      · simp [isRed] at hred

/-- When `noRedRed t = true` and `pathTriggers k t = false`, `Sb.ins` and `Sf.ins` return the exact
same tree. -/
theorem sb_ins_eq_sf_ins {k v : Int} {t : Tree}
    (hnr : noRedRed t = true) (hpt : pathTriggers k t = false) :
    Sb_no_balance_insert_1.ins k v t = Sf.ins k v t := by
  induction t with
  | E => rfl
  | T c l y vy r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := (noRedRed_T_iff c l y vy r).mp hnr
    simp only [pathTriggers, Bool.or_eq_false_iff] at hpt
    obtain ⟨htrig, hrec⟩ := hpt
    simp only [Sb_no_balance_insert_1.ins, Sf.ins]
    split
    · next hlt =>
      simp only [hlt, ite_true] at hrec
      rw [ihl hl hrec]
      cases c with
      | R => rfl
      | B =>
        symm
        apply balance_eq_T_of_not_rr _ (not_rr_of_noRedRed hr)
        rw [← ihl hl hrec]
        cases l with
        | E => exact not_rr_sb_ins_of_blackRoot k v (t := E) rfl
        | T cl ll ly lvy lr =>
          cases cl with
          | B => exact not_rr_sb_ins_of_blackRoot k v (t := T B ll ly lvy lr) rfl
          | R =>
            cases hrr : rr (Sb_no_balance_insert_1.ins k v (T R ll ly lvy lr)) with
            | false => rfl
            | true =>
              exfalso
              obtain ⟨hbll, hblr, hll, hlr⟩ := (noRedRed_T_R ll ly lvy lr).mp hl
              simp only [triggersAtNode, hlt, ite_true] at htrig
              rcases rr_sb_ins_red hl hrr with ⟨hlt', hred'⟩ | ⟨hnotlt', hgt', hred'⟩
              · simp only [hlt', ite_true] at htrig
                have := endsInBlackRightRedChain_of_isRed_sb_ins hll hbll hred'
                simp [this] at htrig
              · simp only [hnotlt', hgt', ite_false, ite_true] at htrig
                have := endsInBlackRightRedChain_of_isRed_sb_ins hlr hblr hred'
                simp [this] at htrig
    · next hnotlt =>
      split
      · next hgt =>
        simp only [hnotlt, hgt, ite_false, ite_true] at hrec
        rw [sb_balance_eq, ihr hr hrec]
      · rfl

/-- **FS**: on any valid RBT where `member` is false, the buggy and correct `insert` return the
exact same tree. -/
theorem fix_soundness (x : Input) (hv : Valid x) (hm : member x = false) :
    Sb_no_balance_insert_1.insert x.k x.v x.t = Sf.insert x.k x.v x.t := by
  have hnr : noRedRed x.t = true := ((isRBT_iff x.t).mp hv).2.2
  rw [Sb_no_balance_insert_1.insert, Sf.insert, sb_blacken_eq, sb_ins_eq_sf_ins hnr hm]

/-! ## Exact footprint (extra) -/

/-- On every valid input where `member` holds, the fix changes the output tree. Together with
`fix_soundness`, `r = ¬member` is an exact footprint on valid inputs. -/
theorem fix_changes_output (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_no_balance_insert_1.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t := by
  intro heq
  have hb := sb_prop_InsertValid_fails hv hm
  have hf := SpecSf.prop_InsertValid_valid hv x.k x.v
  simp only [SpecSb_no_balance_insert_1.prop_InsertValid, SpecSf.prop_InsertValid, heq] at hb hf
  rw [hb] at hf
  simp at hf

/-! ## Non-vacuity witness -/

/-- `member` is inhabited by a valid RBT. -/
example : ∃ x : Input, Valid x ∧ member x = true :=
  ⟨⟨T B (T R E 0 0 E) 1 0 E, -1, 0⟩, rfl, rfl⟩

end RBT.Claims.no_balance_insert_1
