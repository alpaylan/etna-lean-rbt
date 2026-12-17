import EtnaLean.RBT.Claims.miscolor_balLeft.Pred
import EtnaLean.RBT.Lib.Tree
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/miscolor_balLeft: bug quantification claims

Mutant `miscolor_balLeft`: in `balLeft`'s third branch
(`bl, x, vx, T R (T B a y vy b) z vz c`), `Sb` skips `redden c` and builds
`T R (T B bl x vx a) y vy (balance B b z vz c)`.

- **BS** (`bug_soundness`): PROVED unconditionally (no fuel bound, no `Lib.Sf`).
- **FC** (`fix_correctness`): RESTRICTED to `2 * Sf.size x.t < fuel`; REFUTED without it
  (`fix_correctness_refuted_without_fuel`, symbolic full black tree witness of black-height
  `fuel / 2`).
- **FS** (`fix_soundness`): PROVED unconditionally (no fuel bound, no `Lib.Sf`).
- **Exact footprint** (`fix_changes_on_member`): under `2 * Sf.size x.t < fuel`, valid members
  strictly change output (`Sb x ≠ Sf x`), so `r = ¬b` is an exact, pure-input footprint; without
  the fuel bound, `fcWitness` is a valid member where both return `none` (`fix_agrees_on_fcWitness`).
-/

namespace RBT.Claims.miscolor_balLeft
open RBT Color Tree RBT.SpecLib Etna

/-! ## Shared helpers (no `Lib.Sf` correctness lemmas) -/

private theorem sb_blacken_eq (t : Tree) :
    Sb_miscolor_balLeft.blacken t = Sf.blacken t := by
  cases t <;> rfl

private theorem sb_redden_eq (t : Tree) :
    Sb_miscolor_balLeft.redden t = Sf.redden t := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> rfl

private theorem sb_balance_eq (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    Sb_miscolor_balLeft.balance c l k v r = Sf.balance c l k v r := by
  unfold Sb_miscolor_balLeft.balance Sf.balance
  split
  · rfl
  all_goals split <;> grind

private theorem sb_balRight_eq (l : Tree) (k v : Int) (r : Tree) :
    Sb_miscolor_balLeft.balRight l k v r = Sf.balRight l k v r := by
  cases r with
  | T cr _ _ _ _ =>
    cases cr with
    | R => rfl
    | B =>
      cases l with
      | E => rfl
      | T cl l1 _ _ l2 =>
        cases cl with
        | B => simp [Sb_miscolor_balLeft.balRight, Sf.balRight, sb_balance_eq]
        | R =>
          cases l2 with
          | E => rfl
          | T cl2 _ _ _ _ =>
            cases cl2 with
            | R => rfl
            | B =>
              simp only [Sb_miscolor_balLeft.balRight, Sf.balRight, Bind.bind, Option.bind,
                sb_redden_eq]
              cases Sf.redden l1 <;> simp [sb_balance_eq]
  | E =>
    cases l with
    | E => rfl
    | T cl l1 _ _ l2 =>
      cases cl with
      | B => simp [Sb_miscolor_balLeft.balRight, Sf.balRight, sb_balance_eq]
      | R =>
        cases l2 with
        | E => rfl
        | T cl2 _ _ _ _ =>
          cases cl2 with
          | R => rfl
          | B =>
            simp only [Sb_miscolor_balLeft.balRight, Sf.balRight, Bind.bind, Option.bind,
              sb_redden_eq]
            cases Sf.redden l1 <;> simp [sb_balance_eq]

private theorem sb_balLeft_eq {l : Tree} {k v : Int} {r : Tree}
    (h : isRedRoot l = true ∨ isRedRoot r = false) :
    Sb_miscolor_balLeft.balLeft l k v r = Sf.balLeft l k v r := by
  cases l with
  | E =>
    cases r with
    | E => rfl
    | T cr _ _ _ _ =>
      cases cr with
      | B => simp [Sb_miscolor_balLeft.balLeft, Sf.balLeft, sb_balance_eq]
      | R => simp [isRedRoot] at h
  | T cl _ _ _ _ =>
    cases cl with
    | R => rfl
    | B =>
      cases r with
      | E => rfl
      | T cr _ _ _ _ =>
        cases cr with
        | B => simp [Sb_miscolor_balLeft.balLeft, Sf.balLeft, sb_balance_eq]
        | R => simp [isRedRoot] at h

private theorem sb_join_eq_sf_join_ (f : Nat) :
    ∀ (a b : Tree), Sb_miscolor_balLeft._join a b f = Sf._join a b f := by
  induction f with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro a b
    cases a with
    | E => rfl
    | T ca a1 ak av a2 =>
      cases b with
      | E => cases ca <;> rfl
      | T cb b1 bk bv b2 =>
        cases ca <;> cases cb
        · simp only [Sb_miscolor_balLeft._join, Sf._join, ih]; rfl
        · simp only [Sb_miscolor_balLeft._join, Sf._join, ih]
        · simp only [Sb_miscolor_balLeft._join, Sf._join, ih]
        · simp only [Sb_miscolor_balLeft._join, Sf._join, ih]
          cases Sf._join a2 b1 f with
          | none => rfl
          | some bc =>
            cases bc with
            | E => exact sb_balLeft_eq (Or.inr rfl)
            | T cbc _ _ _ _ =>
              cases cbc with
              | R => rfl
              | B => exact sb_balLeft_eq (Or.inr rfl)

private theorem sb_join_eq_sf_join (a b : Tree) :
    Sb_miscolor_balLeft.join a b = Sf.join a b :=
  sb_join_eq_sf_join_ fuel a b

private theorem isRedRoot_eq_not_blackRoot (t : Tree) : isRedRoot t = !blackRoot t := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> rfl

private theorem blackRoot_balance_B_right_red {l : Tree} {k v : Int}
    {r1 : Tree} {rk rv : Int} {r2 : Tree} (hl : blackRoot l = true) :
    blackRoot (Sf.balance B l k v (T R r1 rk rv r2)) = (blackRoot r1 && blackRoot r2) := by
  cases l with
  | T cl _ _ _ _ =>
    cases cl with
    | R => simp [blackRoot] at hl
    | B => cases r1 <;> (try cases ‹Color›) <;> cases r2 <;> (try cases ‹Color›) <;> rfl
  | E => cases r1 <;> (try cases ‹Color›) <;> cases r2 <;> (try cases ‹Color›) <;> rfl

private theorem blackRoot_balance_B_left_red {l1 : Tree} {lk lv : Int} {l2 : Tree}
    {k v : Int} {r : Tree} (hr : blackRoot r = true) :
    blackRoot (Sf.balance B (T R l1 lk lv l2) k v r) = (blackRoot l1 && blackRoot l2) := by
  cases r with
  | T cr _ _ _ _ =>
    cases cr with
    | R => simp [blackRoot] at hr
    | B => cases l1 <;> (try cases ‹Color›) <;> cases l2 <;> (try cases ‹Color›) <;> rfl
  | E => cases l1 <;> (try cases ‹Color›) <;> cases l2 <;> (try cases ‹Color›) <;> rfl

private theorem Sf_balLeft_black_right {l r1 r2 : Tree} {k v rk rv : Int}
    (hl : blackRoot l = true) :
    Sf.balLeft l k v (T B r1 rk rv r2) = some (Sf.balance B l k v (T R r1 rk rv r2)) := by
  cases l with
  | E => rfl
  | T cl _ _ _ _ => cases cl with | R => simp [blackRoot] at hl | B => rfl

private theorem Sf_balRight_black_left {l1 l2 r : Tree} {lk lv k v : Int}
    (hr : blackRoot r = true) :
    Sf.balRight (T B l1 lk lv l2) k v r = some (Sf.balance B (T R l1 lk lv l2) k v r) := by
  cases r with
  | E => rfl
  | T cr _ _ _ _ => cases cr with | R => simp [blackRoot] at hr | B => rfl

private theorem blackRoot_Sf_balLeft_red_right {l r1 r2 o : Tree} {k v rk rv : Int}
    (h : Sf.balLeft l k v (T R r1 rk rv r2) = some o) : blackRoot o = false := by
  cases l with
  | T cl _ _ _ _ =>
    cases cl with
    | R => simp only [Sf.balLeft, Option.some.injEq] at h; subst h; rfl
    | B =>
      cases r1 with
      | E => simp [Sf.balLeft] at h
      | T cr1 _ _ _ _ =>
        cases cr1 with
        | R => simp [Sf.balLeft] at h
        | B =>
          simp only [Sf.balLeft, Bind.bind, Option.bind] at h
          cases hred : Sf.redden r2 with
          | none => simp [hred] at h
          | some _ => simp only [hred, Option.some.injEq] at h; subst h; rfl
  | E =>
    cases r1 with
    | E => simp [Sf.balLeft] at h
    | T cr1 _ _ _ _ =>
      cases cr1 with
      | R => simp [Sf.balLeft] at h
      | B =>
        simp only [Sf.balLeft, Bind.bind, Option.bind] at h
        cases hred : Sf.redden r2 with
        | none => simp [hred] at h
        | some _ => simp only [hred, Option.some.injEq] at h; subst h; rfl

private theorem blackRoot_Sf_balRight_red_left {l1 l2 r o : Tree} {lk lv k v : Int}
    (h : Sf.balRight (T R l1 lk lv l2) k v r = some o) : blackRoot o = false := by
  cases r with
  | T cr _ _ _ _ =>
    cases cr with
    | R => simp only [Sf.balRight, Option.some.injEq] at h; subst h; rfl
    | B =>
      cases l2 with
      | E => simp [Sf.balRight] at h
      | T cl2 _ _ _ _ =>
        cases cl2 with
        | R => simp [Sf.balRight] at h
        | B =>
          simp only [Sf.balRight, Bind.bind, Option.bind] at h
          cases hred : Sf.redden l1 with
          | none => simp [hred] at h
          | some _ => simp only [hred, Option.some.injEq] at h; subst h; rfl
  | E =>
    cases l2 with
    | E => simp [Sf.balRight] at h
    | T cl2 _ _ _ _ =>
      cases cl2 with
      | R => simp [Sf.balRight] at h
      | B =>
        simp only [Sf.balRight, Bind.bind, Option.bind] at h
        cases hred : Sf.redden l1 with
        | none => simp [hred] at h
        | some _ => simp only [hred, Option.some.injEq] at h; subst h; rfl

/-- On consistent-black-height trees of equal black height, `Sf._join` returns a black-rooted
tree iff `a`'s right spine and `b`'s left spine are all black with black-rooted outer children. -/
private theorem blackRoot_Sf_join_eq (f : Nat) :
    ∀ {a b j : Tree},
      consistentBlackHeight a = true → consistentBlackHeight b = true →
      bh a = bh b →
      Sf._join a b f = some j →
      blackRoot j = (allBlackRightSpine a && allBlackLeftSpine b) := by
  induction f with
  | zero => intro _ _ _ _ _ _ h; simp [Sf._join] at h
  | succ f ih =>
    intro a b j ha hb hab h
    cases a with
    | E =>
      simp only [Sf._join, Option.some.injEq] at h; subst h
      cases b with
      | E => rfl
      | T cb _ _ _ _ => cases cb with | R => rfl | B => simp [bh] at hab
    | T ca a1 ak av a2 =>
      cases b with
      | E =>
        cases ca with
        | R => simp only [Sf._join, Option.some.injEq] at h; subst h; rfl
        | B => simp [bh] at hab
      | T cb b1 bk bv b2 =>
        cases ca <;> cases cb
        · -- R, R
          simp only [Sf._join] at h
          cases hj : Sf._join a2 b1 f with
          | none => simp [hj] at h
          | some bc =>
            simp only [hj] at h
            cases bc with
            | E => simp only [Option.some.injEq] at h; subst h; rfl
            | T cbc _ _ _ _ => cases cbc <;> (simp only [Option.some.injEq] at h; subst h; rfl)
        · -- R, B
          simp only [Sf._join, Bind.bind, Option.bind] at h
          cases hj : Sf._join a2 (T B b1 bk bv b2) f with
          | none => simp [hj] at h
          | some _ => simp only [hj, Option.some.injEq] at h; subst h; rfl
        · -- B, R
          simp only [Sf._join, Bind.bind, Option.bind] at h
          cases hj : Sf._join (T B a1 ak av a2) b1 f with
          | none => simp [hj] at h
          | some _ =>
            simp only [hj, Option.some.injEq] at h; subst h
            simp [blackRoot, allBlackLeftSpine]
        · -- B, B
          obtain ⟨_, ha2, _⟩ := (consistentBlackHeight_T_iff B a1 ak av a2).mp ha
          obtain ⟨hb1, _, _⟩ := (consistentBlackHeight_T_iff B b1 bk bv b2).mp hb
          have hbh : bh a2 = bh b1 := by simp [bh] at hab; omega
          simp only [Sf._join] at h
          cases hj : Sf._join a2 b1 f with
          | none => simp [hj] at h
          | some bc =>
            have hbc := ih ha2 hb1 hbh hj
            simp only [hj] at h
            have hblack_bc : blackRoot bc = true →
                Sf.balLeft a1 ak av (T B bc bk bv b2) = some j →
                blackRoot j = (allBlackRightSpine (T B a1 ak av a2) &&
                  allBlackLeftSpine (T B b1 bk bv b2)) := by
              intro hbbc hbl
              have hsp : allBlackRightSpine a2 = true ∧ allBlackLeftSpine b1 = true := by
                rw [hbbc] at hbc; simpa [Bool.and_eq_true] using hbc.symm
              cases hba1 : blackRoot a1 with
              | false =>
                cases a1 with
                | E => simp [blackRoot] at hba1
                | T ca1 _ _ _ _ =>
                  cases ca1 with
                  | B => simp [blackRoot] at hba1
                  | R =>
                    simp only [Sf.balLeft, Option.some.injEq] at hbl; subst hbl
                    simp [allBlackRightSpine, blackRoot]
              | true =>
                rw [Sf_balLeft_black_right hba1, Option.some.injEq] at hbl; subst hbl
                rw [blackRoot_balance_B_right_red hba1, hbbc]
                simp [allBlackRightSpine, allBlackLeftSpine, hba1, hsp.1, hsp.2]
            cases bc with
            | E => exact hblack_bc rfl h
            | T cbc _ _ _ _ =>
              cases cbc with
              | B => exact hblack_bc rfl h
              | R =>
                simp only [Option.some.injEq] at h; subst h
                simp only [blackRoot] at hbc
                simp only [allBlackRightSpine, allBlackLeftSpine, blackRoot]
                have hfalse : (allBlackRightSpine a2 && allBlackLeftSpine b1) = false := hbc.symm
                cases h1 : allBlackRightSpine a2 <;> cases h2 : allBlackLeftSpine b1 <;> simp_all

/-- On a black-rooted tree with consistent black height, `Sf.del` returns a black-rooted tree
iff `hasBlackDeficitPath` holds. No fuel bound or `noRedRed` is needed. -/
private theorem blackRoot_Sf_del_eq (x : Int) (f : Nat) :
    ∀ {a : Tree} {y vy : Int} {b o : Tree},
      consistentBlackHeight (T B a y vy b) = true →
      Sf.del x (T B a y vy b) f = some o →
      blackRoot o = hasBlackDeficitPath x (T B a y vy b) := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro a y vy b o ht h
    cases f with
    | zero => simp [Sf.del] at h
    | succ f' =>
      obtain ⟨ha, hb, hab⟩ := (consistentBlackHeight_T_iff B a y vy b).mp ht
      simp only [Sf.del, hasBlackDeficitPath] at h ⊢
      split at h
      · -- x < y
        next hlt =>
        simp only [hlt, ite_true]
        cases f' with
        | zero => simp [Sf.delLeft] at h
        | succ f'' =>
          cases a with
          | E =>
            simp only [Sf.delLeft, Bind.bind, Option.bind] at h
            cases hd : Sf.del x E f'' with
            | none => simp [hd] at h
            | some _ => simp only [hd, Option.some.injEq] at h; subst h; simp [blackRoot, hasBlackDeficitPath]
          | T ca a1 ak av a2 =>
            cases ca with
            | R =>
              simp only [Sf.delLeft, Bind.bind, Option.bind] at h
              cases hd : Sf.del x (T R a1 ak av a2) f'' with
              | none => simp [hd] at h
              | some _ => simp only [hd, Option.some.injEq] at h; subst h; simp [blackRoot, hasBlackDeficitPath]
            | B =>
              simp only [Sf.delLeft, Bind.bind, Option.bind] at h
              cases hd : Sf.del x (T B a1 ak av a2) f'' with
              | none => simp [hd] at h
              | some a' =>
                simp only [hd] at h
                have ha' := ih f'' (by omega) ha hd
                cases hba' : blackRoot a' with
                | false =>
                  rw [← ha', hba', Bool.and_false]
                  cases a' with
                  | E => simp [blackRoot] at hba'
                  | T ca' _ _ _ _ =>
                    cases ca' with
                    | B => simp [blackRoot] at hba'
                    | R => simp only [Sf.balLeft, Option.some.injEq] at h; subst h; rfl
                | true =>
                  rw [← ha', hba', Bool.and_true]
                  cases b with
                  | E => simp [bh] at hab
                  | T cb b1 bk bv b2 =>
                    cases cb with
                    | B =>
                      rw [Sf_balLeft_black_right hba', Option.some.injEq] at h; subst h
                      rw [blackRoot_balance_B_right_red hba']; rfl
                    | R =>
                      rw [blackRoot_Sf_balLeft_red_right h]; rfl
      · next hlt =>
        simp only [hlt, ite_false]
        split at h
        · -- y < x
          next hgt =>
          simp only [hgt, ite_true]
          cases f' with
          | zero => simp [Sf.delRight] at h
          | succ f'' =>
            cases b with
            | E =>
              simp only [Sf.delRight, Bind.bind, Option.bind] at h
              cases hd : Sf.del x E f'' with
              | none => simp [hd] at h
              | some _ => simp only [hd, Option.some.injEq] at h; subst h; simp [blackRoot, hasBlackDeficitPath]
            | T cb b1 bk bv b2 =>
              cases cb with
              | R =>
                simp only [Sf.delRight, Bind.bind, Option.bind] at h
                cases hd : Sf.del x (T R b1 bk bv b2) f'' with
                | none => simp [hd] at h
                | some _ => simp only [hd, Option.some.injEq] at h; subst h; simp [blackRoot, hasBlackDeficitPath]
              | B =>
                simp only [Sf.delRight, Bind.bind, Option.bind] at h
                cases hd : Sf.del x (T B b1 bk bv b2) f'' with
                | none => simp [hd] at h
                | some b' =>
                  simp only [hd] at h
                  have hb' := ih f'' (by omega) hb hd
                  cases hbb' : blackRoot b' with
                  | false =>
                    rw [← hb', hbb', Bool.and_false]
                    cases b' with
                    | E => simp [blackRoot] at hbb'
                    | T cb' _ _ _ _ =>
                      cases cb' with
                      | B => simp [blackRoot] at hbb'
                      | R => simp only [Sf.balRight, Option.some.injEq] at h; subst h; rfl
                  | true =>
                    rw [← hb', hbb', Bool.and_true]
                    cases a with
                    | E => simp [bh] at hab
                    | T ca a1 ak av a2 =>
                      cases ca with
                      | B =>
                        rw [Sf_balRight_black_left hbb', Option.some.injEq] at h; subst h
                        rw [blackRoot_balance_B_left_red hbb']; rfl
                      | R =>
                        rw [blackRoot_Sf_balRight_red_left h]; rfl
        · -- x = y
          next hgt =>
          simp only [hgt, ite_false]
          exact blackRoot_Sf_join_eq fuel ha hb hab h

/-! ## Fix soundness (FS) -/

/-- Off `hasLeftRedSiblingTrigger`, `Sb.del` and `Sf.del` agree identically on any tree with
consistent black height (no fuel bound and no `noRedRed` needed). -/
private theorem Sb_del_eq_Sf_del (x : Int) (f : Nat) :
    ∀ {t : Tree},
      consistentBlackHeight t = true →
      hasLeftRedSiblingTrigger x t = false →
      Sb_miscolor_balLeft.del x t f = Sf.del x t f := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro t ht hm
    cases f with
    | zero => rfl
    | succ f' =>
      cases t with
      | E => rfl
      | T c a y vy b =>
        obtain ⟨ha, hb, _⟩ := (consistentBlackHeight_T_iff c a y vy b).mp ht
        simp only [Sb_miscolor_balLeft.del, Sf.del]
        simp only [hasLeftRedSiblingTrigger] at hm
        split
        · next hlt =>
          simp only [hlt, ite_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hm
          obtain ⟨hbranch, hma⟩ := hm
          cases f' with
          | zero => rfl
          | succ f'' =>
            cases a with
            | E =>
              simp only [Sb_miscolor_balLeft.delLeft, Sf.delLeft, Bind.bind, Option.bind]
              rw [ih f'' (by omega) ha hma]
            | T ca a1 ak av a2 =>
              cases ca with
              | R =>
                simp only [Sb_miscolor_balLeft.delLeft, Sf.delLeft, Bind.bind, Option.bind]
                rw [ih f'' (by omega) ha hma]
              | B =>
                simp only [Sb_miscolor_balLeft.delLeft, Sf.delLeft, Bind.bind, Option.bind]
                rw [ih f'' (by omega) ha hma]
                cases hd : Sf.del x (T B a1 ak av a2) f'' with
                | none => rfl
                | some a' =>
                  apply sb_balLeft_eq
                  rcases hbranch with hrb | hdef
                  · exact Or.inr hrb
                  · left
                    rw [isRedRoot_eq_not_blackRoot, blackRoot_Sf_del_eq x f'' ha hd, hdef]; rfl
        · split
          · next hlt hgt =>
            simp only [hlt, hgt, ite_false, ite_true] at hm
            cases f' with
            | zero => rfl
            | succ f'' =>
              cases b with
              | E =>
                simp only [Sb_miscolor_balLeft.delRight, Sf.delRight, Bind.bind, Option.bind]
                rw [ih f'' (by omega) hb hm]
              | T cb b1 bk bv b2 =>
                cases cb with
                | R =>
                  simp only [Sb_miscolor_balLeft.delRight, Sf.delRight, Bind.bind, Option.bind]
                  rw [ih f'' (by omega) hb hm]
                | B =>
                  simp only [Sb_miscolor_balLeft.delRight, Sf.delRight, Bind.bind, Option.bind]
                  rw [ih f'' (by omega) hb hm]
                  cases Sf.del x (T B b1 bk bv b2) f'' with
                  | none => rfl
                  | some b' => exact sb_balRight_eq a y vy b'
          · exact sb_join_eq_sf_join a b

/-- **Fix soundness (FS)**: on every valid non-member, `Sb.delete` and `Sf.delete` return the
exact same `Option Tree` (unconditional: no fuel bound needed). -/
theorem fix_soundness (x : Input) (hv : Valid x) (hm : member x = false) :
    Sb_miscolor_balLeft.delete x.k x.t = Sf.delete x.k x.t := by
  have hh : consistentBlackHeight x.t = true := ((isRBT_iff x.t).mp hv).2.1
  simp only [Sb_miscolor_balLeft.delete, Sf.delete, Bind.bind, Option.bind]
  rw [Sb_del_eq_Sf_del x.k fuel hh hm]
  cases Sf.del x.k x.t fuel with
  | none => rfl
  | some _ => simp [sb_blacken_eq]

/-! ## Bug soundness (BS) -/

private theorem balance_B_eq_T_of_noRedRed {l : Tree} {k v : Int} {r : Tree}
    (hl : noRedRed l = true) (hr : noRedRed r = true) :
    Sf.balance B l k v r = T B l k v r := by
  unfold Sf.balance
  split
  · simp [noRedRed, blackRoot] at hl
  · simp [noRedRed, blackRoot] at hl
  · simp [noRedRed, blackRoot] at hr
  · simp [noRedRed, blackRoot] at hr
  · rfl

private theorem consistentBlackHeight_blacken_eq (t : Tree) :
    consistentBlackHeight (Sf.blacken t) = consistentBlackHeight t := by
  cases t with
  | E => rfl
  | T _ _ _ _ _ =>
    apply Bool.eq_iff_iff.mpr
    simp [Sf.blacken, consistentBlackHeight_T_iff]

/-- Whenever `Sb.del` succeeds on a valid RBT satisfying `hasLeftRedSiblingTrigger`, its output
is red-rooted and violates `consistentBlackHeight`. -/
private theorem Sb_del_of_member (x : Int) (f : Nat) :
    ∀ {t o : Tree},
      consistentBlackHeight t = true →
      noRedRed t = true →
      hasLeftRedSiblingTrigger x t = true →
      Sb_miscolor_balLeft.del x t f = some o →
      isRedRoot o = true ∧ consistentBlackHeight o = false := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro t o ht ct hm h
    cases f with
    | zero => simp [Sb_miscolor_balLeft.del] at h
    | succ f' =>
      cases t with
      | E => simp [hasLeftRedSiblingTrigger] at hm
      | T c a y vy b =>
        obtain ⟨ha, hb, hab⟩ := (consistentBlackHeight_T_iff c a y vy b).mp ht
        obtain ⟨ca, cb, _⟩ := (noRedRed_T_iff c a y vy b).mp ct
        simp only [Sb_miscolor_balLeft.del] at h
        simp only [hasLeftRedSiblingTrigger] at hm
        split at h
        · next hlt =>
          simp only [hlt, ite_true] at hm
          cases f' with
          | zero => simp [Sb_miscolor_balLeft.delLeft] at h
          | succ f'' =>
            cases a with
            | E => simp [hasBlackDeficitPath, hasLeftRedSiblingTrigger] at hm
            | T ca' a1 ak av a2 =>
              cases ca' with
              | R =>
                simp only [hasBlackDeficitPath, Bool.and_false, Bool.false_or] at hm
                simp only [Sb_miscolor_balLeft.delLeft, Bind.bind, Option.bind] at h
                cases hd : Sb_miscolor_balLeft.del x (T R a1 ak av a2) f'' with
                | none => simp [hd] at h
                | some a' =>
                  simp only [hd, Option.some.injEq] at h; subst h
                  obtain ⟨_, hbad⟩ := ih f'' (by omega) ha ca hm hd
                  refine ⟨rfl, Bool.eq_false_iff.mpr fun hcbh => ?_⟩
                  have := ((consistentBlackHeight_T_iff R a' y vy b).mp hcbh).1
                  simp [hbad] at this
              | B =>
                simp only [Sb_miscolor_balLeft.delLeft, Bind.bind, Option.bind] at h
                cases hd : Sb_miscolor_balLeft.del x (T B a1 ak av a2) f'' with
                | none => simp [hd] at h
                | some a' =>
                  simp only [hd] at h
                  cases hma : hasLeftRedSiblingTrigger x (T B a1 ak av a2) with
                  | true =>
                    obtain ⟨hra', hbad⟩ := ih f'' (by omega) ha ca hma hd
                    cases a' with
                    | E => simp [isRedRoot] at hra'
                    | T ca'' a1' ak' av' a2' =>
                      cases ca'' with
                      | B => simp [isRedRoot] at hra'
                      | R =>
                        simp only [Sb_miscolor_balLeft.balLeft, Option.some.injEq] at h; subst h
                        refine ⟨rfl, Bool.eq_false_iff.mpr fun hcbh => ?_⟩
                        have hleft := ((consistentBlackHeight_T_iff R _ y vy b).mp hcbh).1
                        have hleftR : consistentBlackHeight (T R a1' ak' av' a2') = true := by
                          simpa [consistentBlackHeight_T_iff] using hleft
                        simp [hbad] at hleftR
                  | false =>
                    simp only [hma, Bool.or_false, Bool.and_eq_true] at hm
                    obtain ⟨hrb, hdef⟩ := hm
                    have hsf : Sf.del x (T B a1 ak av a2) f'' = some a' := by
                      rw [← Sb_del_eq_Sf_del x f'' ha hma]; exact hd
                    have hba' : blackRoot a' = true := by
                      rw [blackRoot_Sf_del_eq x f'' ha hsf]; exact hdef
                    cases b with
                    | E => simp [isRedRoot] at hrb
                    | T cb' bl bz bv br =>
                      cases cb' with
                      | B => simp [isRedRoot] at hrb
                      | R =>
                        obtain ⟨hbl, _, hb_eq⟩ := (consistentBlackHeight_T_iff R bl bz bv br).mp hb
                        obtain ⟨hb_bl, _, cbl, cbr⟩ := (noRedRed_T_R bl bz bv br).mp cb
                        cases bl with
                        | E => simp [bh] at hab
                        | T cbl' ba by' bvy bb =>
                          cases cbl' with
                          | R => simp [blackRoot] at hb_bl
                          | B =>
                            obtain ⟨_, _, hbab⟩ :=
                              (consistentBlackHeight_T_iff B ba by' bvy bb).mp hbl
                            obtain ⟨_, cbb⟩ := (noRedRed_T_B ba by' bvy bb).mp cbl
                            have ho : o = T R (T B a' y vy ba) by' bvy
                                (Sb_miscolor_balLeft.balance B bb bz bv br) := by
                              cases a' with
                              | E => simpa [Sb_miscolor_balLeft.balLeft] using h.symm
                              | T ca'' _ _ _ _ =>
                                cases ca'' with
                                | R => simp [blackRoot] at hba'
                                | B => simpa [Sb_miscolor_balLeft.balLeft] using h.symm
                            rw [ho, sb_balance_eq, balance_B_eq_T_of_noRedRed cbb cbr]
                            refine ⟨rfl, Bool.eq_false_iff.mpr fun hcbh => ?_⟩
                            have hr_cbh := ((consistentBlackHeight_T_iff R _ by' bvy _).mp hcbh).2.1
                            have hbb_eq :=
                              ((consistentBlackHeight_T_iff B bb bz bv br).mp hr_cbh).2.2
                            simp [bh] at hb_eq; omega
        · next hlt =>
          simp only [hlt, ite_false] at hm
          split at h
          · next hgt =>
            simp only [hgt, ite_true] at hm
            cases f' with
            | zero => simp [Sb_miscolor_balLeft.delRight] at h
            | succ f'' =>
              cases b with
              | E => simp [hasLeftRedSiblingTrigger] at hm
              | T cb' b1 bk bv b2 =>
                cases cb' with
                | R =>
                  simp only [Sb_miscolor_balLeft.delRight, Bind.bind, Option.bind] at h
                  cases hd : Sb_miscolor_balLeft.del x (T R b1 bk bv b2) f'' with
                  | none => simp [hd] at h
                  | some b' =>
                    simp only [hd, Option.some.injEq] at h; subst h
                    obtain ⟨_, hbad⟩ := ih f'' (by omega) hb cb hm hd
                    refine ⟨rfl, Bool.eq_false_iff.mpr fun hcbh => ?_⟩
                    have := ((consistentBlackHeight_T_iff R a y vy b').mp hcbh).2.1
                    simp [hbad] at this
                | B =>
                  simp only [Sb_miscolor_balLeft.delRight, Bind.bind, Option.bind] at h
                  cases hd : Sb_miscolor_balLeft.del x (T B b1 bk bv b2) f'' with
                  | none => simp [hd] at h
                  | some b' =>
                    simp only [hd] at h
                    obtain ⟨hrb', hbad⟩ := ih f'' (by omega) hb cb hm hd
                    cases b' with
                    | E => simp [isRedRoot] at hrb'
                    | T cb'' b1' bk' bv' b2' =>
                      cases cb'' with
                      | B => simp [isRedRoot] at hrb'
                      | R =>
                        simp only [Sb_miscolor_balLeft.balRight, Option.some.injEq] at h; subst h
                        refine ⟨rfl, Bool.eq_false_iff.mpr fun hcbh => ?_⟩
                        have hright := ((consistentBlackHeight_T_iff R a y vy _).mp hcbh).2.1
                        have hrightR : consistentBlackHeight (T R b1' bk' bv' b2') = true := by
                          simpa [consistentBlackHeight_T_iff] using hright
                        simp [hbad] at hrightR
          · next hgt => simp [hgt] at hm

/-- **Bug soundness (BS)**: on every valid member, `prop_DeleteValid` fails on `Sb`
(unconditional: no fuel bound needed). -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  have hrbt : isRBT x.t = true := hv
  obtain ⟨_, hh, hc⟩ := (isRBT_iff x.t).mp hrbt
  intro hp
  apply hp
  simp only [SpecSb_miscolor_balLeft.prop_DeleteValid, implies, hrbt, ite_true]
  cases hdel : Sb_miscolor_balLeft.delete x.k x.t with
  | none => rfl
  | some t' =>
    simp only [Sb_miscolor_balLeft.delete, Bind.bind, Option.bind] at hdel
    cases hd : Sb_miscolor_balLeft.del x.k x.t fuel with
    | none => simp [hd] at hdel
    | some o =>
      simp only [hd, Option.some.injEq] at hdel; subst hdel
      have hbad := (Sb_del_of_member x.k fuel hh hc hm hd).2
      have hcbh : consistentBlackHeight (Sb_miscolor_balLeft.blacken o) = false := by
        rw [sb_blacken_eq, consistentBlackHeight_blacken_eq, hbad]
      simp [isRBT, hcbh]

/-! ## Fix correctness (FC), restricted by fuel and refuted without it -/

/-- **Fix correctness (FC, restricted)**: under the library's fuel bound `2 * Sf.size x.t < fuel`,
`Sf` satisfies `prop_DeleteValid` on every valid member (in fact every valid input). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true)
    (hf : 2 * Sf.size x.t < fuel) : Pf x := by
  unfold Pf Holds
  rw [SpecSf.prop_DeleteValid_valid hv hf x.k]
  decide

/-! ### Refutation of FC without the fuel bound -/

/-- Complete all-black BST of height `n` whose keys lie strictly in `(lo, lo + 2^n)`. -/
def fullB (lo : Int) : Nat → Tree
  | 0 => E
  | n + 1 =>
    let mid := lo + (2 : Int) ^ n
    T B (fullB lo n) mid 0 (fullB mid n)

private theorem int_pow_two_pos (n : Nat) : (1 : Int) ≤ (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

private theorem fullB_bst_bounds (lo : Int) (n : Nat) :
    isBST (fullB lo n) = true ∧
      ∀ kv ∈ toList (fullB lo n), lo < kv.1 ∧ kv.1 < lo + (2 : Int) ^ n := by
  induction n generalizing lo with
  | zero => simp [fullB, isBST, toList]
  | succ n ih =>
    have hpow : (1 : Int) ≤ (2 : Int) ^ n := int_pow_two_pos n
    have hpow2 : (2 : Int) ^ (n + 1) = (2 : Int) ^ n + (2 : Int) ^ n := by
      rw [Int.pow_succ]; omega
    obtain ⟨hl_bst, hl_b⟩ := ih lo
    obtain ⟨hr_bst, hr_b⟩ := ih (lo + (2 : Int) ^ n)
    refine ⟨(isBST_T_iff B _ _ 0 _).mpr ⟨hl_bst, hr_bst,
      fun kv hkv => (hl_b kv hkv).2, fun kv hkv => (hr_b kv hkv).1⟩, ?_⟩
    intro kv hkv
    simp only [fullB, toList, List.append_assoc, List.singleton_append,
      List.mem_append, List.mem_cons] at hkv
    rcases hkv with h | rfl | h
    · have := hl_b kv h; omega
    · dsimp; omega
    · have := hr_b kv h; omega

private theorem fullB_bh (lo : Int) (n : Nat) :
    consistentBlackHeight (fullB lo n) = true ∧ bh (fullB lo n) = n := by
  induction n generalizing lo with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hl, hbl⟩ := ih lo
    obtain ⟨hr, hbr⟩ := ih (lo + (2 : Int) ^ n)
    exact ⟨(consistentBlackHeight_T_iff B _ _ 0 _).mpr ⟨hl, hr, by omega⟩, by simp [fullB, bh, hbl]⟩

private theorem fullB_noRedRed (lo : Int) (n : Nat) :
    noRedRed (fullB lo n) = true ∧ blackRoot (fullB lo n) = true := by
  induction n generalizing lo with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ⟨(noRedRed_T_B _ _ 0 _).mpr ⟨(ih lo).1, (ih _).1⟩, rfl⟩

private theorem fullB_isBlackTwoNode (lo : Int) (n : Nat) :
    isBlackTwoNode (fullB lo (n + 1)) = true := by
  simp [fullB, isBlackTwoNode, (fullB_noRedRed lo n).2, (fullB_noRedRed _ n).2]

private theorem fullB_hasBlackDeficitPath_one (n : Nat) :
    hasBlackDeficitPath 1 (fullB 0 (n + 1)) = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hgt : (1 : Int) < (0 : Int) + (2 : Int) ^ (n + 1) := by
      have := int_pow_two_pos n; rw [Int.pow_succ]; omega
    change hasBlackDeficitPath 1
      (T B (fullB 0 (n + 1)) ((0 : Int) + (2 : Int) ^ (n + 1)) 0
        (fullB ((0 : Int) + (2 : Int) ^ (n + 1)) (n + 1))) = true
    simp only [hasBlackDeficitPath, hgt, ite_true, Bool.and_eq_true]
    exact ⟨fullB_isBlackTwoNode _ n, ih⟩

private theorem Sf_delLeft_fullB_none (n : Nat) {k v : Int} {dr : Tree} {f : Nat}
    (hf : f ≤ 2 * n + 1)
    (hrec : ∀ {f' : Nat}, f' ≤ 2 * n → Sf.del 1 (fullB 0 (n + 1)) f' = none) :
    Sf.delLeft 1 (fullB 0 (n + 1)) k v dr f = none := by
  cases f with
  | zero => rfl
  | succ f' =>
    change (Sf.del 1 (fullB 0 (n + 1)) f' >>= fun t' => Sf.balLeft t' k v dr) = none
    rw [hrec (by omega)]; rfl

private theorem Sf_del_fullB_none (n : Nat) :
    ∀ {f : Nat}, f ≤ 2 * n → Sf.del 1 (fullB 0 (n + 1)) f = none := by
  induction n with
  | zero =>
    intro f hf
    have : f = 0 := by omega
    subst this; rfl
  | succ n ih =>
    intro f hf
    cases f with
    | zero => rfl
    | succ f' =>
      have hgt : (1 : Int) < (0 : Int) + (2 : Int) ^ (n + 1) := by
        have := int_pow_two_pos n; rw [Int.pow_succ]; omega
      change Sf.del 1
        (T B (fullB 0 (n + 1)) ((0 : Int) + (2 : Int) ^ (n + 1)) 0
          (fullB ((0 : Int) + (2 : Int) ^ (n + 1)) (n + 1))) (f' + 1) = none
      simp only [Sf.del, hgt, ite_true]
      exact Sf_delLeft_fullB_none n (by omega) ih

/-- Helper builder for the symbolic FC counterexample at arbitrary black-height `m`. -/
def fcTree (m : Nat) : Tree :=
  let step : Int := (2 : Int) ^ m
  T B (fullB 0 m) step 0 (T R (fullB step m) (step + step) 0 (fullB (step + step) m))

/-- Symbolic witness showing FC fails without a fuel bound (`black-height = fuel / 2 + 1`). -/
def fcWitness : Input := ⟨fcTree (fuel / 2), 1⟩

private theorem fcTree_isRBT (m : Nat) : isRBT (fcTree m) = true := by
  unfold fcTree; dsimp only
  have hstep : (1 : Int) ≤ (2 : Int) ^ m := int_pow_two_pos m
  obtain ⟨hl_bst, hl_b⟩ := fullB_bst_bounds 0 m
  obtain ⟨h1_bst, h1_b⟩ := fullB_bst_bounds ((2 : Int) ^ m) m
  obtain ⟨h2_bst, h2_b⟩ := fullB_bst_bounds ((2 : Int) ^ m + (2 : Int) ^ m) m
  have hdr_bst :
      isBST (T R (fullB ((2 : Int) ^ m) m) ((2 : Int) ^ m + (2 : Int) ^ m) 0
        (fullB ((2 : Int) ^ m + (2 : Int) ^ m) m)) = true :=
    (isBST_T_iff R _ _ 0 _).mpr ⟨h1_bst, h2_bst,
      fun kv hkv => (h1_b kv hkv).2, fun kv hkv => (h2_b kv hkv).1⟩
  refine (isRBT_iff _).mpr ⟨?_, ?_, ?_⟩
  · refine (isBST_T_iff B _ _ 0 _).mpr ⟨hl_bst, hdr_bst,
      fun kv hkv => by have := (hl_b kv hkv).2; omega, fun kv hkv => ?_⟩
    simp only [toList, List.append_assoc, List.singleton_append,
      List.mem_append, List.mem_cons] at hkv
    rcases hkv with h | rfl | h
    · exact (h1_b kv h).1
    · dsimp; omega
    · have := (h2_b kv h).1; omega
  · have hdl := fullB_bh 0 m
    have h1 := fullB_bh ((2 : Int) ^ m) m
    have h2 := fullB_bh ((2 : Int) ^ m + (2 : Int) ^ m) m
    exact (consistentBlackHeight_T_iff B _ _ 0 _).mpr
      ⟨hdl.1, (consistentBlackHeight_T_iff R _ _ 0 _).mpr ⟨h1.1, h2.1, by omega⟩,
        by simp [bh, hdl.2, h1.2]⟩
  · have hdl := fullB_noRedRed 0 m
    have h1 := fullB_noRedRed ((2 : Int) ^ m) m
    have h2 := fullB_noRedRed ((2 : Int) ^ m + (2 : Int) ^ m) m
    exact (noRedRed_T_B _ _ 0 _).mpr
      ⟨hdl.1, (noRedRed_T_R _ _ 0 _).mpr ⟨h1.2, h2.2, h1.1, h2.1⟩⟩

private theorem fcWitness_valid : Valid fcWitness :=
  fcTree_isRBT (fuel / 2)

private theorem fcTree_member (n : Nat) :
    hasLeftRedSiblingTrigger 1 (fcTree (n + 1)) = true := by
  have hgt : (1 : Int) < (2 : Int) ^ (n + 1) := by
    rw [Int.pow_succ]; have := int_pow_two_pos n; omega
  unfold fcTree; dsimp only
  simp only [hasLeftRedSiblingTrigger, hgt, ite_true, isRedRoot, Bool.true_and, Bool.or_eq_true]
  exact Or.inl (fullB_hasBlackDeficitPath_one n)

private theorem fcWitness_member : member fcWitness = true := by
  show hasLeftRedSiblingTrigger 1 (fcTree (fuel / 2)) = true
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel / 2 ≠ 0 by unfold fuel; omega)
  rw [hn]; exact fcTree_member n

private theorem Sf_del_fcTree_none (n : Nat) :
    Sf.del 1 (fcTree (n + 1)) (2 * (n + 1)) = none := by
  have hgt : (1 : Int) < (2 : Int) ^ (n + 1) := by
    rw [Int.pow_succ]; have := int_pow_two_pos n; omega
  unfold fcTree; dsimp only
  have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [h2]; simp only [Sf.del, hgt, ite_true]
  exact Sf_delLeft_fullB_none n (by omega) (Sf_del_fullB_none n)

private theorem Sf_delete_eq_none_of_del {k : Int} {t : Tree}
    (h : Sf.del k t fuel = none) : Sf.delete k t = none := by
  simp [Sf.delete, h]

private theorem fcWitness_Sf_delete_none : Sf.delete fcWitness.k fcWitness.t = none := by
  apply Sf_delete_eq_none_of_del
  show Sf.del 1 (fcTree (fuel / 2)) fuel = none
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel / 2 ≠ 0 by unfold fuel; omega)
  have hf : fuel = 2 * (n + 1) := by unfold fuel at hn ⊢; omega
  rw [hn, hf]; exact Sf_del_fcTree_none n

/-- **FC is refuted without a fuel bound**: `fcWitness` is a valid member on which `Sf.delete`
exhausts `fuel = 100000` and returns `none`, so `prop_DeleteValid` evaluates to `some false`. -/
theorem fix_correctness_refuted_without_fuel :
    ∃ x : Input, Valid x ∧ member x = true ∧ ¬ Pf x := by
  refine ⟨fcWitness, fcWitness_valid, fcWitness_member, ?_⟩
  have hrbt : isRBT fcWitness.t = true := fcWitness_valid
  intro hpf; apply hpf
  simp [SpecSf.prop_DeleteValid, implies, hrbt, fcWitness_Sf_delete_none]

/-! ## Exact footprint (`r = ¬b` under fuel) and non-vacuity -/

/-- Under the fuel bound, `Sb` and `Sf` strictly disagree on every valid member. Combined with
`fix_soundness`, `r = ¬b` is an exact, pure-input footprint on valid inputs within fuel. -/
theorem fix_changes_on_member (x : Input) (hv : Valid x) (hm : member x = true)
    (hf : 2 * Sf.size x.t < fuel) :
    Sb_miscolor_balLeft.delete x.k x.t ≠ Sf.delete x.k x.t := by
  intro heq
  have hfail : ¬ P x := bug_soundness x hv hm
  have hpass : Pf x := fix_correctness x hv hm hf
  apply hfail
  unfold P Holds SpecSb_miscolor_balLeft.prop_DeleteValid
  rw [heq]; exact hpass

private theorem fullB_no_trigger (lo : Int) (n : Nat) :
    hasLeftRedSiblingTrigger 1 (fullB lo n) = false := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    change hasLeftRedSiblingTrigger 1
      (T B (fullB lo n) (lo + (2 : Int) ^ n) 0 (fullB (lo + (2 : Int) ^ n) n)) = false
    simp only [hasLeftRedSiblingTrigger]
    split
    · have hnr : isRedRoot (fullB (lo + (2 : Int) ^ n) n) = false := by
        rw [isRedRoot_eq_not_blackRoot, (fullB_noRedRed _ n).2]; rfl
      simp [hnr, ih]
    · split
      · exact ih _
      · rfl

private theorem Sb_del_fcTree_none (n : Nat) :
    Sb_miscolor_balLeft.del 1 (fcTree (n + 1)) (2 * (n + 1)) = none := by
  have hgt : (1 : Int) < (2 : Int) ^ (n + 1) := by
    rw [Int.pow_succ]; have := int_pow_two_pos n; omega
  unfold fcTree; dsimp only
  have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [h2]; simp only [Sb_miscolor_balLeft.del, hgt, ite_true]
  change (Sb_miscolor_balLeft.del 1 (fullB 0 (n + 1)) (2 * n) >>=
    fun t' => Sb_miscolor_balLeft.balLeft t' _ 0 _) = none
  rw [Sb_del_eq_Sf_del 1 (2 * n) (fullB_bh 0 _).1 (fullB_no_trigger 0 _),
    Sf_del_fullB_none n (by omega)]
  rfl

private theorem Sb_delete_eq_none_of_del {k : Int} {t : Tree}
    (h : Sb_miscolor_balLeft.del k t fuel = none) : Sb_miscolor_balLeft.delete k t = none := by
  simp [Sb_miscolor_balLeft.delete, h]

/-- Without the fuel bound, `Sb` and `Sf` agree (`= none`) on the valid member `fcWitness`. -/
theorem fix_agrees_on_fcWitness :
    Sb_miscolor_balLeft.delete fcWitness.k fcWitness.t =
      Sf.delete fcWitness.k fcWitness.t := by
  rw [fcWitness_Sf_delete_none]
  apply Sb_delete_eq_none_of_del
  show Sb_miscolor_balLeft.del 1 (fcTree (fuel / 2)) fuel = none
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel / 2 ≠ 0 by unfold fuel; omega)
  have hf : fuel = 2 * (n + 1) := by unfold fuel at hn ⊢; omega
  rw [hn, hf]; exact Sb_del_fcTree_none n

/-- Minimal 5-node witness showing `Valid ∧ member` is non-vacuous. -/
def exampleWitness : Input :=
  ⟨T B (T B E 0 0 E) 1 0 (T R (T B E 2 0 E) 3 0 (T B E 4 0 E)), 0⟩

theorem exampleWitness_valid_member : Valid exampleWitness ∧ member exampleWitness = true := by
  unfold Valid; decide

end RBT.Claims.miscolor_balLeft
