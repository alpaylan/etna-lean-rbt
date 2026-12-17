import EtnaLean.RBT.Claims.miscolor_delete.Pred
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/miscolor_delete: bug-quantification claims

S is `delete x.k x.t`. The mutant `Sb_miscolor_delete` omits the final `blacken` from `Sf.delete`,
returning `del x.k x.t fuel` directly.

- **BS**: PROVED unconditionally (no fuel hypothesis, no `Sf` correctness theorems).
- **FC**: RESTRICTED to `2 * Sf.size x.t < fuel` (from `SpecSf.prop_DeleteValid_valid`); REFUTED
  without the fuel bound via a symbolic valid RBT (`fcWitness`) whose root has two red children
  over complete black trees of black height `fuel / 2`.
- **FS**: REFUTED by the 1-node witness `{ t := T B E 0 0 E, k := 1 }` (`decide`).
- **FS quantified**:
  1. **Refinement**: `Sf.delete k t = (Sb.delete k t).map Sf.blacken` (unconditional).
  2. **Projection `α`**: `α(o) = o.map (fun t' => (toList t', isRBT t'))`, with factoring lemma
     `POut_congr_alpha` and unconditional `fix_soundness_alpha` / `fix_soundness_P` (no fuel
     bound, no `Sf` correctness theorems).
  3. **Exact pure-input footprint `r`**: `footprint x = !missOrRedAlongPath x.k x.t`. Soundness
     holds unconditionally (no `Sf` correctness theorems); exactness holds under
     `2 * Sf.size x.t < fuel` (and is refuted without it by `fcWitness`). `b ⊆ ¬r`, `¬r ⊄ b`, and
     every valid input in `¬r \ b` within fuel satisfies `P` (100% collateral root-color change,
     0% predicate incompleteness).
-/

namespace RBT.Claims.miscolor_delete
open RBT Color Tree RBT.SpecLib Etna

/-! ## 1. Bridge between `Sb_miscolor_delete` and `Sf`, and refinement -/

theorem Sb_redden_eq (t : Tree) : Sb_miscolor_delete.redden t = Sf.redden t := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> rfl

theorem Sb_balance_eq (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    Sb_miscolor_delete.balance c l k v r = Sf.balance c l k v r := by
  unfold Sb_miscolor_delete.balance Sf.balance
  split <;> simp_all

theorem Sb_balLeft_eq (l : Tree) (k v : Int) (r : Tree) :
    Sb_miscolor_delete.balLeft l k v r = Sf.balLeft l k v r := by
  unfold Sb_miscolor_delete.balLeft Sf.balLeft
  split <;> simp_all [Sb_balance_eq, Sb_redden_eq]

theorem Sb_balRight_eq (l : Tree) (k v : Int) (r : Tree) :
    Sb_miscolor_delete.balRight l k v r = Sf.balRight l k v r := by
  unfold Sb_miscolor_delete.balRight Sf.balRight
  split <;> simp_all [Sb_balance_eq, Sb_redden_eq]

theorem Sb_join__eq (f : Nat) :
    ∀ a b : Tree, Sb_miscolor_delete._join a b f = Sf._join a b f := by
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
        · simp only [Sb_miscolor_delete._join, Sf._join, ih]
          cases Sf._join a2 b1 f with
          | none => rfl
          | some bc => cases bc with | E => rfl | T cbc _ _ _ _ => cases cbc <;> rfl
        · simp only [Sb_miscolor_delete._join, Sf._join, ih]
        · simp only [Sb_miscolor_delete._join, Sf._join, ih]
        · simp only [Sb_miscolor_delete._join, Sf._join, ih, Sb_balLeft_eq]
          cases Sf._join a2 b1 f with
          | none => rfl
          | some bc => cases bc with | E => rfl | T cbc _ _ _ _ => cases cbc <;> rfl

theorem Sb_join_eq (a b : Tree) : Sb_miscolor_delete.join a b = Sf.join a b :=
  Sb_join__eq fuel a b

theorem Sb_del_eq_mutual (k : Int) (f : Nat) :
    (∀ t, Sb_miscolor_delete.del k t f = Sf.del k t f) ∧
    (∀ dl dy dvy dr,
      Sb_miscolor_delete.delLeft k dl dy dvy dr f = Sf.delLeft k dl dy dvy dr f) ∧
    (∀ dl dy dvy dr,
      Sb_miscolor_delete.delRight k dl dy dvy dr f = Sf.delRight k dl dy dvy dr f) := by
  induction f with
  | zero => exact ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | succ f ih =>
    obtain ⟨ihd, ihl, ihr⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro t
      cases t with
      | E => rfl
      | T c a y vy b =>
        simp only [Sb_miscolor_delete.del, Sf.del, ihl, ihr, Sb_join_eq]
    · intro dl dy dvy dr
      cases dl with
      | E => simp only [Sb_miscolor_delete.delLeft, Sf.delLeft, ihd]
      | T cl al ax avx ar =>
        cases cl <;> simp only [Sb_miscolor_delete.delLeft, Sf.delLeft, ihd, Sb_balLeft_eq]
    · intro dl dy dvy dr
      cases dr with
      | E => simp only [Sb_miscolor_delete.delRight, Sf.delRight, ihd]
      | T cr bl bx bvx br =>
        cases cr <;> simp only [Sb_miscolor_delete.delRight, Sf.delRight, ihd, Sb_balRight_eq]

theorem Sb_delete_eq_Sf_del (k : Int) (t : Tree) :
    Sb_miscolor_delete.delete k t = Sf.del k t fuel :=
  (Sb_del_eq_mutual k fuel).1 t

/-- Refinement: `Sf.delete` is `Sb.delete` followed by `Option.map Sf.blacken`. -/
theorem fix_refinement (x : Input) :
    Sf.delete x.k x.t = (Sb_miscolor_delete.delete x.k x.t).map Sf.blacken := by
  rw [Sb_delete_eq_Sf_del]
  unfold Sf.delete
  cases Sf.del x.k x.t fuel <;> rfl

/-! ## 2. Root-color and root-red-red characterization of `Sf.del` (only `SpecLib`) -/

/-- Does `t` have a red root with at least one red child? -/
def hasRedRedRoot : Tree → Bool
  | T R l _ _ r => isRed l || isRed r
  | _ => false

theorem isRed_eq_not_blackRoot (t : Tree) : isRed t = !blackRoot t := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> rfl

theorem isRed_eq_false_iff_blackRoot (t : Tree) : isRed t = false ↔ blackRoot t = true := by
  rw [isRed_eq_not_blackRoot]
  cases blackRoot t <;> simp

theorem isRed_eq_false_iff_blacken_eq (t : Tree) : isRed t = false ↔ Sf.blacken t = t := by
  cases t with
  | E => simp [isRed, Sf.blacken]
  | T c _ _ _ _ => cases c <;> simp [isRed, Sf.blacken]

theorem eq_E_of_blackRoot_of_bh_zero {t : Tree} (hb : blackRoot t = true) (hh : bh t = 0) :
    t = E := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> simp [blackRoot, bh] at hb hh

theorem noRedRed_false_of_hasRedRedRoot {t : Tree} (h : hasRedRedRoot t = true) :
    noRedRed t = false := by
  cases t with
  | E => simp [hasRedRedRoot] at h
  | T c l k v r =>
    cases c with
    | B => simp [hasRedRedRoot] at h
    | R =>
      simp only [hasRedRedRoot, Bool.or_eq_true, isRed_eq_not_blackRoot, Bool.not_eq_true'] at h
      rcases h with hl | hr
      · simp [noRedRed, hl]
      · simp [noRedRed, hr]

theorem noRedRed_blacken_eq_of_hasRedRedRoot_false {t : Tree} (h : hasRedRedRoot t = false) :
    noRedRed (Sf.blacken t) = noRedRed t := by
  cases t with
  | E => rfl
  | T c l k v r =>
    cases c with
    | B => rfl
    | R =>
      simp only [hasRedRedRoot, Bool.or_eq_false_iff, isRed_eq_false_iff_blackRoot] at h
      simp [Sf.blacken, noRedRed, h.1, h.2]

theorem consistentBlackHeight_blacken_eq (t : Tree) :
    consistentBlackHeight (Sf.blacken t) = consistentBlackHeight t := by
  cases t with
  | E => rfl
  | T c l k v r =>
    cases c <;> simp [Sf.blacken, consistentBlackHeight, blackHeightGo]

theorem hasRedRedRoot_balance_B (tl : Tree) (k v : Int) (tr : Tree) :
    hasRedRedRoot (Sf.balance B tl k v tr) = false := by
  unfold Sf.balance
  split <;> rfl

theorem isRed_balance_B_right {l : Tree} {k v : Int} {a : Tree} {rk rv : Int} {b : Tree}
    (hl : isRed l = false) :
    isRed (Sf.balance B l k v (T R a rk rv b)) = (isRed a || isRed b) := by
  unfold Sf.balance
  split
  · simp [isRed] at hl
  · simp [isRed] at hl
  · simp_all [isRed]
  · simp_all [isRed]
  · have ha : isRed a = false := by
      cases a with | E => rfl | T ca _ _ _ _ => cases ca with | B => rfl | R => grind
    have hb : isRed b = false := by
      cases b with | E => rfl | T cb _ _ _ _ => cases cb with | B => rfl | R => grind
    rw [ha, hb]; rfl

theorem isRed_balance_B_left {a : Tree} {lk lv : Int} {b : Tree} {k v : Int} {r : Tree}
    (hr : isRed r = false) :
    isRed (Sf.balance B (T R a lk lv b) k v r) = (isRed a || isRed b) := by
  unfold Sf.balance
  split
  · simp_all [isRed]
  · simp_all [isRed]
  · simp [isRed] at hr
  · simp [isRed] at hr
  · have ha : isRed a = false := by
      cases a with | E => rfl | T ca _ _ _ _ => cases ca with | B => rfl | R => grind
    have hb : isRed b = false := by
      cases b with | E => rfl | T cb _ _ _ _ => cases cb with | B => rfl | R => grind
    rw [ha, hb]; rfl

theorem isRed_balance_B_right_of_noRedRed {l : Tree} {k v : Int} {a : Tree} {rk rv : Int}
    {b : Tree} (hl : noRedRed l = true) :
    isRed (Sf.balance B l k v (T R a rk rv b)) = (isRed a || isRed b) := by
  unfold Sf.balance
  split
  · simp [noRedRed, blackRoot] at hl
  · simp [noRedRed, blackRoot] at hl
  · simp_all [isRed]
  · simp_all [isRed]
  · have ha : isRed a = false := by
      cases a with | E => rfl | T ca _ _ _ _ => cases ca with | B => rfl | R => grind
    have hb : isRed b = false := by
      cases b with | E => rfl | T cb _ _ _ _ => cases cb with | B => rfl | R => grind
    rw [ha, hb]; rfl

theorem isRed_balance_B_left_of_noRedRed {a : Tree} {lk lv : Int} {b : Tree} {k v : Int}
    {r : Tree} (hr : noRedRed r = true) :
    isRed (Sf.balance B (T R a lk lv b) k v r) = (isRed a || isRed b) := by
  unfold Sf.balance
  split
  · simp_all [isRed]
  · simp_all [isRed]
  · simp [noRedRed, blackRoot] at hr
  · simp [noRedRed, blackRoot] at hr
  · have ha : isRed a = false := by
      cases a with | E => rfl | T ca _ _ _ _ => cases ca with | B => rfl | R => grind
    have hb : isRed b = false := by
      cases b with | E => rfl | T cb _ _ _ _ => cases cb with | B => rfl | R => grind
    rw [ha, hb]; rfl

theorem isRed_balLeft {l : Tree} {k v : Int} {r t' : Tree}
    (h : Sf.balLeft l k v r = some t') :
    isRed t' = (isRed r || hasRedChild r || isRed l) := by
  unfold Sf.balLeft at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp [isRed]
  · simp only [Option.some.injEq] at h; subst h
    have hl : isRed l = false := by
      cases l with
      | E => rfl
      | T c _ _ _ _ => cases c with | B => rfl | R => grind
    rw [isRed_balance_B_right hl, hl]
    simp [isRed, hasRedChild]
  · simp only [Bind.bind, Option.bind] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; simp [isRed]
  · simp at h

theorem isRed_balRight {l : Tree} {k v : Int} {r t' : Tree}
    (h : Sf.balRight l k v r = some t') :
    isRed t' = (isRed l || hasRedChild l || isRed r) := by
  unfold Sf.balRight at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp [isRed]
  · simp only [Option.some.injEq] at h; subst h
    have hr : isRed r = false := by
      cases r with
      | E => rfl
      | T c _ _ _ _ => cases c with | B => rfl | R => grind
    rw [isRed_balance_B_left hr, hr]
    simp [isRed, hasRedChild]
  · simp only [Bind.bind, Option.bind] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; simp [isRed]
  · simp at h

theorem hasRedRedRoot_balLeft_of_blackRoot {l : Tree} {k v : Int} {r t' : Tree}
    (hr : blackRoot r = true) (h : Sf.balLeft l k v r = some t') :
    hasRedRedRoot t' = false := by
  unfold Sf.balLeft at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    simp only [hasRedRedRoot]
    rw [(isRed_eq_false_iff_blackRoot r).mpr hr]
    rfl
  · simp only [Option.some.injEq] at h; subst h
    exact hasRedRedRoot_balance_B ..
  · simp [blackRoot] at hr
  · simp at h

theorem hasRedRedRoot_balRight_of_blackRoot {l : Tree} {k v : Int} {r t' : Tree}
    (hl : blackRoot l = true) (h : Sf.balRight l k v r = some t') :
    hasRedRedRoot t' = false := by
  unfold Sf.balRight at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    simp only [hasRedRedRoot]
    rw [(isRed_eq_false_iff_blackRoot l).mpr hl]
    rfl
  · simp only [Option.some.injEq] at h; subst h
    exact hasRedRedRoot_balance_B ..
  · simp [blackRoot] at hl
  · simp at h

theorem hasRedRedRoot_balLeft_of_red {l : Tree} {k v : Int} {rl : Tree} {rk rv : Int}
    {rr t' : Tree} (hrr : noRedRed (T R rl rk rv rr) = true)
    (h : Sf.balLeft l k v (T R rl rk rv rr) = some t') :
    hasRedRedRoot t' = (hasRedChild rr || isRed l) := by
  unfold Sf.balLeft at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp [hasRedRedRoot, isRed]
  · simp_all
  · next bl _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq =>
    cases heq
    simp only [Bind.bind, Option.bind] at h
    have hl : isRed bl = false := by
      cases bl with | E => rfl | T cl _ _ _ _ => cases cl with | B => rfl | R => grind
    cases rr with
    | E => simp [Sf.redden] at h
    | T crr c1 ck cv c2 =>
      cases crr with
      | R => simp [Sf.redden] at h
      | B =>
        simp only [Sf.redden, Option.some.injEq] at h; subst h
        obtain ⟨_, _, crl_nr, _⟩ := (noRedRed_T_R _ _ _ _).mp hrr
        obtain ⟨_, cb⟩ := (noRedRed_T_B _ _ _ _).mp crl_nr
        simp only [hasRedRedRoot, hasRedChild]
        rw [isRed_balance_B_right_of_noRedRed cb, hl]
        simp [isRed]
  · simp at h

theorem hasRedRedRoot_balRight_of_red {ll : Tree} {lk lv : Int} {lr : Tree} {k v : Int}
    {r t' : Tree} (hll : noRedRed (T R ll lk lv lr) = true)
    (h : Sf.balRight (T R ll lk lv lr) k v r = some t') :
    hasRedRedRoot t' = (hasRedChild ll || isRed r) := by
  unfold Sf.balRight at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp [hasRedRedRoot, isRed]
  · simp_all
  · next _ _ br _ _ _ _ _ _ _ _ _ _ _ heq _ =>
    cases heq
    simp only [Bind.bind, Option.bind] at h
    have hr : isRed br = false := by
      cases br with | E => rfl | T cr _ _ _ _ => cases cr with | B => rfl | R => grind
    cases ll with
    | E => simp [Sf.redden] at h
    | T cll a1 ak av a2 =>
      cases cll with
      | R => simp [Sf.redden] at h
      | B =>
        simp only [Sf.redden, Option.some.injEq] at h; subst h
        obtain ⟨_, _, _, clr_nr⟩ := (noRedRed_T_R _ _ _ _).mp hll
        obtain ⟨cb, _⟩ := (noRedRed_T_B _ _ _ _).mp clr_nr
        simp only [hasRedRedRoot, hasRedChild]
        rw [isRed_balance_B_left_of_noRedRed cb, hr]
        simp [isRed]
  · simp at h

theorem isRed_join (f : Nat) :
    ∀ {a b t' : Tree},
      consistentBlackHeight a = true → consistentBlackHeight b = true → bh a = bh b →
      Sf._join a b f = some t' →
      isRed t' = (redNearRightSpine a || redNearLeftSpine b) := by
  induction f with
  | zero => intro _ _ _ _ _ _ h; simp [Sf._join] at h
  | succ f ih =>
    intro a b t' ha hb hab h
    cases a with
    | E =>
      simp only [Sf._join, Option.some.injEq] at h; subst h
      cases b with
      | E => rfl
      | T cb _ _ _ _ =>
        cases cb with
        | R => rfl
        | B => simp [bh] at hab
    | T ca a1 ak av a2 =>
      cases b with
      | E =>
        cases ca with
        | R =>
          simp only [Sf._join, Option.some.injEq] at h; subst h; rfl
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
            | T cbc _ _ _ _ =>
              cases cbc <;> (simp only [Option.some.injEq] at h; subst h; rfl)
        · -- R, B
          simp only [Sf._join, Bind.bind, Option.bind] at h
          cases hj : Sf._join a2 (T B b1 bk bv b2) f with
          | none => simp [hj] at h
          | some t'' => simp only [hj, Option.some.injEq] at h; subst h; rfl
        · -- B, R
          simp only [Sf._join, Bind.bind, Option.bind] at h
          cases hj : Sf._join (T B a1 ak av a2) b1 f with
          | none => simp [hj] at h
          | some t'' =>
            simp only [hj, Option.some.injEq] at h; subst h
            simp [isRed, redNearLeftSpine]
        · -- B, B
          obtain ⟨_, ha2, hba⟩ := (consistentBlackHeight_T_iff B a1 ak av a2).mp ha
          obtain ⟨hb1, _, hbb⟩ := (consistentBlackHeight_T_iff B b1 bk bv b2).mp hb
          have hbh : bh a2 = bh b1 := by simp [bh] at hab; omega
          simp only [Sf._join] at h
          cases hj : Sf._join a2 b1 f with
          | none => simp [hj] at h
          | some bc =>
            have hbc := ih ha2 hb1 hbh hj
            simp only [hj] at h
            cases bc with
            | E =>
              rw [isRed_balLeft h]
              simp only [redNearRightSpine, redNearLeftSpine, isRed, hasRedChild] at hbc ⊢
              grind
            | T cbc b' z vz c' =>
              cases cbc with
              | R =>
                simp only [Option.some.injEq] at h; subst h
                simp only [redNearRightSpine, redNearLeftSpine, isRed] at hbc ⊢
                grind
              | B =>
                rw [isRed_balLeft h]
                simp only [redNearRightSpine, redNearLeftSpine, isRed, hasRedChild] at hbc ⊢
                grind

theorem isRed_del_mutual (k : Int) (f : Nat) :
    (∀ {t t' : Tree}, consistentBlackHeight t = true → Sf.del k t f = some t' →
      isRed t' = missOrRedAlongPath k t) ∧
    (∀ {dl : Tree} {dy dvy : Int} {dr t' : Tree}, consistentBlackHeight dl = true →
      Sf.delLeft k dl dy dvy dr f = some t' →
      isRed t' = match dl with
        | T B _ _ _ _ => isRed dr || hasRedChild dr || missOrRedAlongPath k dl
        | _ => true) ∧
    (∀ {dl : Tree} {dy dvy : Int} {dr t' : Tree}, consistentBlackHeight dr = true →
      Sf.delRight k dl dy dvy dr f = some t' →
      isRed t' = match dr with
        | T B _ _ _ _ => isRed dl || hasRedChild dl || missOrRedAlongPath k dr
        | _ => true) := by
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ h; simp [Sf.del] at h
    · intro _ _ _ _ _ _ h; simp [Sf.delLeft] at h
    · intro _ _ _ _ _ _ h; simp [Sf.delRight] at h
  | succ f ih =>
    obtain ⟨ihd, ihl, ihr⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro t t' ht h
      cases t with
      | E => simp only [Sf.del, Option.some.injEq] at h; subst h; rfl
      | T c l y vy r =>
        obtain ⟨hl, hr, hab⟩ := (consistentBlackHeight_T_iff c l y vy r).mp ht
        simp only [Sf.del] at h
        simp only [missOrRedAlongPath]
        split at h
        · next hlt =>
          simp only [hlt, ite_true]
          exact ihl hl h
        · next hlt =>
          split at h
          · next hgt =>
            simp only [hlt, hgt, ite_false, ite_true]
            exact ihr hr h
          · next hgt =>
            simp only [hlt, hgt, ite_false]
            exact isRed_join fuel hl hr hab h
    · intro dl dy dvy dr t' hdl h
      cases dl with
      | E =>
        simp only [Sf.delLeft, Bind.bind, Option.bind] at h
        cases hd : Sf.del k E f with
        | none => simp [hd] at h
        | some s => simp only [hd, Option.some.injEq] at h; subst h; rfl
      | T cl al ax avx ar =>
        cases cl with
        | R =>
          simp only [Sf.delLeft, Bind.bind, Option.bind] at h
          cases hd : Sf.del k (T R al ax avx ar) f with
          | none => simp [hd] at h
          | some s => simp only [hd, Option.some.injEq] at h; subst h; rfl
        | B =>
          simp only [Sf.delLeft, Bind.bind, Option.bind] at h
          cases hd : Sf.del k (T B al ax avx ar) f with
          | none => simp [hd] at h
          | some s =>
            simp only [hd] at h
            rw [isRed_balLeft h, ihd hdl hd]
    · intro dl dy dvy dr t' hdr h
      cases dr with
      | E =>
        simp only [Sf.delRight, Bind.bind, Option.bind] at h
        cases hd : Sf.del k E f with
        | none => simp [hd] at h
        | some s => simp only [hd, Option.some.injEq] at h; subst h; rfl
      | T cr bl bx bvx br =>
        cases cr with
        | R =>
          simp only [Sf.delRight, Bind.bind, Option.bind] at h
          cases hd : Sf.del k (T R bl bx bvx br) f with
          | none => simp [hd] at h
          | some s => simp only [hd, Option.some.injEq] at h; subst h; rfl
        | B =>
          simp only [Sf.delRight, Bind.bind, Option.bind] at h
          cases hd : Sf.del k (T B bl bx bvx br) f with
          | none => simp [hd] at h
          | some s =>
            simp only [hd] at h
            rw [isRed_balRight h, ihd hdr hd]

theorem isRed_del {k : Int} {f : Nat} {t t' : Tree}
    (ht : consistentBlackHeight t = true) (h : Sf.del k t f = some t') :
    isRed t' = missOrRedAlongPath k t :=
  (isRed_del_mutual k f).1 ht h

theorem hasRedRedRoot_join_of_blackRoot {f : Nat} {a b t' : Tree}
    (ha : blackRoot a = true) (hb : blackRoot b = true) (h : Sf._join a b f = some t') :
    hasRedRedRoot t' = false := by
  cases f with
  | zero => simp [Sf._join] at h
  | succ f =>
    cases a with
    | E =>
      simp only [Sf._join, Option.some.injEq] at h; subst h
      cases b with
      | E => rfl
      | T cb _ _ _ _ => cases cb with | B => rfl | R => simp [blackRoot] at hb
    | T ca a1 ak av a2 =>
      cases ca with
      | R => simp [blackRoot] at ha
      | B =>
        cases b with
        | E => simp only [Sf._join, Option.some.injEq] at h; subst h; rfl
        | T cb b1 bk bv b2 =>
          cases cb with
          | R => simp [blackRoot] at hb
          | B =>
            simp only [Sf._join] at h
            cases hj : Sf._join a2 b1 f with
            | none => simp [hj] at h
            | some bc =>
              simp only [hj] at h
              cases bc with
              | E => exact hasRedRedRoot_balLeft_of_blackRoot rfl h
              | T cbc _ _ _ _ =>
                cases cbc with
                | R => simp only [Option.some.injEq] at h; subst h; rfl
                | B => exact hasRedRedRoot_balLeft_of_blackRoot rfl h

/-- Helper: when both children of a node are black-rooted, `del` on the node never produces a
root-level red-red violation. -/
theorem hasRedRedRoot_del_black_children {k : Int} {f : Nat} {c : Color}
    {l : Tree} {y vy : Int} {r t' : Tree}
    (hl : blackRoot l = true) (hr : blackRoot r = true)
    (h : Sf.del k (T c l y vy r) f = some t') :
    hasRedRedRoot t' = false := by
  cases f with
  | zero => simp [Sf.del] at h
  | succ f' =>
    simp only [Sf.del] at h
    split at h
    · cases f' with
      | zero => simp [Sf.delLeft] at h
      | succ f'' =>
        cases l with
        | E =>
          simp only [Sf.delLeft, Bind.bind, Option.bind] at h
          cases hd : Sf.del k E f'' with
          | none => simp [hd] at h
          | some s =>
            simp only [hd, Option.some.injEq] at h; subst h
            cases f'' with
            | zero => simp [Sf.del] at hd
            | succ _ =>
              simp only [Sf.del, Option.some.injEq] at hd; subst hd
              simp only [hasRedRedRoot]
              rw [(isRed_eq_false_iff_blackRoot r).mpr hr]
              rfl
        | T cl al ax avx ar =>
          cases cl with
          | R => simp [blackRoot] at hl
          | B =>
            simp only [Sf.delLeft, Bind.bind, Option.bind] at h
            cases hd : Sf.del k (T B al ax avx ar) f'' with
            | none => simp [hd] at h
            | some s =>
              simp only [hd] at h
              exact hasRedRedRoot_balLeft_of_blackRoot hr h
    · split at h
      · cases f' with
        | zero => simp [Sf.delRight] at h
        | succ f'' =>
          cases r with
          | E =>
            simp only [Sf.delRight, Bind.bind, Option.bind] at h
            cases hd : Sf.del k E f'' with
            | none => simp [hd] at h
            | some s =>
              simp only [hd, Option.some.injEq] at h; subst h
              cases f'' with
              | zero => simp [Sf.del] at hd
              | succ _ =>
                simp only [Sf.del, Option.some.injEq] at hd; subst hd
                simp only [hasRedRedRoot]
                rw [(isRed_eq_false_iff_blackRoot l).mpr hl]
                rfl
          | T cr bl bx bvx br =>
            cases cr with
            | R => simp [blackRoot] at hr
            | B =>
              simp only [Sf.delRight, Bind.bind, Option.bind] at h
              cases hd : Sf.del k (T B bl bx bvx br) f'' with
              | none => simp [hd] at h
              | some s =>
                simp only [hd] at h
                exact hasRedRedRoot_balRight_of_blackRoot hl h
      · exact hasRedRedRoot_join_of_blackRoot hl hr h

/-- Single-step unfolding lemmas for `Sf.join` at `fuel = 99999 + 1` (avoids looping `simp`). -/
theorem Sf_join_E_left (b : Tree) : Sf.join E b = some b := rfl

theorem Sf_join_E_right (c : Color) (a1 : Tree) (ak av : Int) (a2 : Tree) :
    Sf.join (T c a1 ak av a2) E = some (T c a1 ak av a2) := by
  cases c <;> rfl

theorem Sf_join_R_R (a1 : Tree) (ak av : Int) (a2 b1 : Tree) (bk bv : Int) (b2 : Tree) :
    Sf.join (T R a1 ak av a2) (T R b1 bk bv b2) =
      match Sf._join a2 b1 99999 with
      | none => none
      | some (T R b' z vz c') => some (T R (T R a1 ak av b') z vz (T R c' bk bv b2))
      | some bc => some (T R a1 ak av (T R bc bk bv b2)) := rfl

theorem Sf_join_R_B (a1 : Tree) (ak av : Int) (a2 b1 : Tree) (bk bv : Int) (b2 : Tree) :
    Sf.join (T R a1 ak av a2) (T B b1 bk bv b2) =
      (Sf._join a2 (T B b1 bk bv b2) 99999).bind (fun t' => some (T R a1 ak av t')) := rfl

theorem Sf_join_B_R (a1 : Tree) (ak av : Int) (a2 b1 : Tree) (bk bv : Int) (b2 : Tree) :
    Sf.join (T B a1 ak av a2) (T R b1 bk bv b2) =
      (Sf._join (T B a1 ak av a2) b1 99999).bind (fun t' => some (T R t' bk bv b2)) := rfl

/-- Exact characterization of `member`: on every valid RBT, whenever `Sf.del x.k x.t f = some t'`,
`t'` has a root-level red-red violation iff `member x = true`. -/
theorem hasRedRedRoot_del {x : Input} {f : Nat} {t' : Tree}
    (hv : Valid x) (h : Sf.del x.k x.t f = some t') :
    hasRedRedRoot t' = member x := by
  obtain ⟨hbst, hcbh, hnr⟩ := (isRBT_iff x.t).mp hv
  cases ht : x.t with
  | E =>
    rw [ht] at h
    cases f with
    | zero => simp [Sf.del] at h
    | succ _ =>
      simp only [Sf.del, Option.some.injEq] at h; subst h
      simp [member, ht, hasRedRedRoot]
  | T c l y vy r =>
    rw [ht] at hbst hcbh hnr h
    cases c with
    | R =>
      obtain ⟨hbl, hbr, _, _⟩ := (noRedRed_T_R l y vy r).mp hnr
      simp only [member, ht]
      exact hasRedRedRoot_del_black_children hbl hbr h
    | B =>
      obtain ⟨hbl_bst, hbr_bst, hlk, hrk⟩ := (isBST_T_iff B l y vy r).mp hbst
      obtain ⟨hl_cbh, hr_cbh, hbh⟩ := (consistentBlackHeight_T_iff B l y vy r).mp hcbh
      obtain ⟨hl_nr, hr_nr⟩ := (noRedRed_T_B l y vy r).mp hnr
      cases l with
      | E =>
        cases r with
        | E =>
          simp only [member, ht]
          exact hasRedRedRoot_del_black_children rfl rfl h
        | T cr rl rx rvx rr =>
          cases cr with
          | B =>
            simp only [member, ht]
            exact hasRedRedRoot_del_black_children rfl rfl h
          | R =>
            -- Case D: T B E y vy (T R E rx rvx E)
            obtain ⟨_, _, hbh_r⟩ := (consistentBlackHeight_T_iff R rl rx rvx rr).mp hr_cbh
            obtain ⟨hbrl, hbrr, _, _⟩ := (noRedRed_T_R rl rx rvx rr).mp hr_nr
            have hrlE : rl = E := eq_E_of_blackRoot_of_bh_zero hbrl (by simp [bh] at hbh; omega)
            have hrrE : rr = E := eq_E_of_blackRoot_of_bh_zero hbrr (by simp [bh] at hbh hbh_r; omega)
            subst hrlE; subst hrrE
            have hyrx : y < rx := hrk (rx, rvx) (by simp [toList])
            simp only [member, ht]
            cases f with
            | zero => simp [Sf.del] at h
            | succ f' =>
              simp only [Sf.del] at h
              split at h
              · next hlt =>
                cases f' with
                | zero => simp [Sf.delLeft] at h
                | succ f'' =>
                  cases f'' with
                  | zero => simp [Sf.delLeft, Sf.del] at h
                  | succ _ =>
                    simp only [Sf.delLeft, Sf.del, Bind.bind, Option.bind, Option.some.injEq] at h
                    subst h
                    have hne1 : x.k ≠ rx := by omega
                    have hne2 : x.k ≠ y := by omega
                    simp [hasRedRedRoot, isRed, hne1, hne2]
              · next hlt =>
                split at h
                · next hgt =>
                  cases f' with
                  | zero => simp [Sf.delRight] at h
                  | succ f'' =>
                    simp only [Sf.delRight, Bind.bind, Option.bind] at h
                    cases hd : Sf.del x.k (T R E rx rvx E) f'' with
                    | none => simp [hd] at h
                    | some s =>
                      simp only [hd, Option.some.injEq] at h; subst h
                      have hs := isRed_del hr_cbh hd
                      simp only [hasRedRedRoot]
                      rw [hs]
                      simp only [isRed, Bool.false_or, missOrRedAlongPath,
                        redNearRightSpine, redNearLeftSpine, Bool.or_self]
                      by_cases h1 : x.k < rx
                      · have hne1 : x.k ≠ rx := by omega
                        have hne2 : x.k ≠ y := by omega
                        simp [h1, hne1, hne2]
                      · by_cases h2 : rx < x.k
                        · have hne1 : x.k ≠ rx := by omega
                          have hne2 : x.k ≠ y := by omega
                          simp [h1, h2, hne1, hne2]
                        · have heq : x.k = rx := by omega
                          simp [heq]
                · next hgt =>
                  have heq : x.k = y := by omega
                  rw [Sf_join_E_left] at h
                  simp only [Option.some.injEq] at h; subst h
                  simp [hasRedRedRoot, isRed, heq]
      | T cl ll lx lvx lr =>
        cases cl with
        | B =>
          cases r with
          | E =>
            simp only [member, ht]
            exact hasRedRedRoot_del_black_children rfl rfl h
          | T cr rl rx rvx rr =>
            cases cr with
            | B =>
              simp only [member, ht]
              exact hasRedRedRoot_del_black_children rfl rfl h
            | R =>
              -- Case F: T B (T B ll lx lvx lr) y vy (T R rl rx rvx rr)
              obtain ⟨hrl_cbh, _, _⟩ := (consistentBlackHeight_T_iff R rl rx rvx rr).mp hr_cbh
              obtain ⟨_, hbrr, _, _⟩ := (noRedRed_T_R rl rx rvx rr).mp hr_nr
              simp only [member, ht]
              cases f with
              | zero => simp [Sf.del] at h
              | succ f' =>
                simp only [Sf.del] at h
                by_cases hgt : y < x.k
                · have hlt : ¬ x.k < y := by omega
                  simp only [hlt, hgt, ite_false, ite_true] at h ⊢
                  cases f' with
                  | zero => simp [Sf.delRight] at h
                  | succ f'' =>
                    simp only [Sf.delRight, Bind.bind, Option.bind] at h
                    cases hd : Sf.del x.k (T R rl rx rvx rr) f'' with
                    | none => simp [hd] at h
                    | some s =>
                      simp only [hd, Option.some.injEq] at h; subst h
                      simp only [hasRedRedRoot]
                      rw [isRed_del hr_cbh hd]
                      rfl
                · by_cases hlt : x.k < y
                  · simp only [hlt, hgt, ite_true, ite_false] at h ⊢
                    cases f' with
                    | zero => simp [Sf.delLeft] at h
                    | succ f'' =>
                      simp only [Sf.delLeft, Bind.bind, Option.bind] at h
                      cases hd : Sf.del x.k (T B ll lx lvx lr) f'' with
                      | none => simp [hd] at h
                      | some s =>
                        simp only [hd] at h
                        rw [hasRedRedRoot_balLeft_of_red hr_nr h, isRed_del hl_cbh hd]
                  · simp only [hlt, hgt, ite_false] at h ⊢
                    rw [Sf_join_B_R] at h
                    simp only [Option.bind] at h
                    cases hj : Sf._join (T B ll lx lvx lr) rl 99999 with
                    | none => simp [hj] at h
                    | some s =>
                      simp only [hj, Option.some.injEq] at h; subst h
                      have hbh' : bh (T B ll lx lvx lr) = bh rl := by simp [bh] at hbh ⊢; exact hbh
                      have hs := isRed_join 99999 hl_cbh hrl_cbh hbh' hj
                      simp only [hasRedRedRoot]
                      rw [hs, (isRed_eq_false_iff_blackRoot rr).mpr hbrr, Bool.or_false]
        | R =>
          cases r with
          | E =>
            -- Case C: T B (T R E lx lvx E) y vy E
            obtain ⟨_, _, hbh_l⟩ := (consistentBlackHeight_T_iff R ll lx lvx lr).mp hl_cbh
            obtain ⟨hbll, hblr, _, _⟩ := (noRedRed_T_R ll lx lvx lr).mp hl_nr
            have hllE : ll = E := eq_E_of_blackRoot_of_bh_zero hbll (by simp [bh] at hbh; omega)
            have hlrE : lr = E := eq_E_of_blackRoot_of_bh_zero hblr (by simp [bh] at hbh hbh_l; omega)
            subst hllE; subst hlrE
            have hlxy : lx < y := hlk (lx, lvx) (by simp [toList])
            simp only [member, ht]
            cases f with
            | zero => simp [Sf.del] at h
            | succ f' =>
              simp only [Sf.del] at h
              split at h
              · next hlt =>
                cases f' with
                | zero => simp [Sf.delLeft] at h
                | succ f'' =>
                  simp only [Sf.delLeft, Bind.bind, Option.bind] at h
                  cases hd : Sf.del x.k (T R E lx lvx E) f'' with
                  | none => simp [hd] at h
                  | some s =>
                    simp only [hd, Option.some.injEq] at h; subst h
                    have hs := isRed_del hl_cbh hd
                    simp only [hasRedRedRoot]
                    rw [hs]
                    simp only [isRed, Bool.or_false, missOrRedAlongPath,
                      redNearRightSpine, redNearLeftSpine, Bool.or_self]
                    by_cases h1 : x.k < lx
                    · have hne1 : x.k ≠ lx := by omega
                      have hne2 : x.k ≠ y := by omega
                      simp [h1, hne1, hne2]
                    · by_cases h2 : lx < x.k
                      · have hne1 : x.k ≠ lx := by omega
                        have hne2 : x.k ≠ y := by omega
                        simp [h1, h2, hne1, hne2]
                      · have heq : x.k = lx := by omega
                        simp [heq]
              · next hlt =>
                split at h
                · next hgt =>
                  cases f' with
                  | zero => simp [Sf.delRight] at h
                  | succ f'' =>
                    cases f'' with
                    | zero => simp [Sf.delRight, Sf.del] at h
                    | succ _ =>
                      simp only [Sf.delRight, Sf.del, Bind.bind, Option.bind, Option.some.injEq] at h
                      subst h
                      have hne1 : x.k ≠ lx := by omega
                      have hne2 : x.k ≠ y := by omega
                      simp [hasRedRedRoot, isRed, hne1, hne2]
                · next hgt =>
                  have heq : x.k = y := by omega
                  rw [Sf_join_E_right] at h
                  simp only [Option.some.injEq] at h; subst h
                  simp [hasRedRedRoot, isRed, heq]
          | T cr rl rx rvx rr =>
            cases cr with
            | R =>
              -- Case B: T B (T R ...) y vy (T R ...)
              simp only [member, ht]
              cases f with
              | zero => simp [Sf.del] at h
              | succ f' =>
                simp only [Sf.del] at h
                split at h
                · cases f' with
                  | zero => simp [Sf.delLeft] at h
                  | succ f'' =>
                    simp only [Sf.delLeft, Bind.bind, Option.bind] at h
                    cases hd : Sf.del x.k (T R ll lx lvx lr) f'' with
                    | none => simp [hd] at h
                    | some s => simp only [hd, Option.some.injEq] at h; subst h; simp [hasRedRedRoot, isRed]
                · split at h
                  · cases f' with
                    | zero => simp [Sf.delRight] at h
                    | succ f'' =>
                      simp only [Sf.delRight, Bind.bind, Option.bind] at h
                      cases hd : Sf.del x.k (T R rl rx rvx rr) f'' with
                      | none => simp [hd] at h
                      | some s => simp only [hd, Option.some.injEq] at h; subst h; simp [hasRedRedRoot, isRed]
                  · rw [Sf_join_R_R] at h
                    cases hj : Sf._join lr rl 99999 with
                    | none => simp [hj] at h
                    | some bc =>
                      simp only [hj] at h
                      cases bc with
                      | E => simp only [Option.some.injEq] at h; subst h; simp [hasRedRedRoot, isRed]
                      | T cbc _ _ _ _ =>
                        cases cbc <;> (simp only [Option.some.injEq] at h; subst h; simp [hasRedRedRoot, isRed])
            | B =>
              -- Case E: T B (T R ll lx lvx lr) y vy (T B rl rx rvx rr)
              obtain ⟨_, hlr_cbh, hbh_l⟩ := (consistentBlackHeight_T_iff R ll lx lvx lr).mp hl_cbh
              obtain ⟨hbll, _, _, _⟩ := (noRedRed_T_R ll lx lvx lr).mp hl_nr
              simp only [member, ht]
              cases f with
              | zero => simp [Sf.del] at h
              | succ f' =>
                simp only [Sf.del] at h
                by_cases hlt : x.k < y
                · simp only [hlt, ite_true] at h ⊢
                  cases f' with
                  | zero => simp [Sf.delLeft] at h
                  | succ f'' =>
                    simp only [Sf.delLeft, Bind.bind, Option.bind] at h
                    cases hd : Sf.del x.k (T R ll lx lvx lr) f'' with
                    | none => simp [hd] at h
                    | some s =>
                      simp only [hd, Option.some.injEq] at h; subst h
                      simp only [hasRedRedRoot]
                      rw [isRed_del hl_cbh hd]
                      simp [isRed]
                · by_cases hgt : y < x.k
                  · simp only [hlt, hgt, ite_false, ite_true] at h ⊢
                    cases f' with
                    | zero => simp [Sf.delRight] at h
                    | succ f'' =>
                      simp only [Sf.delRight, Bind.bind, Option.bind] at h
                      cases hd : Sf.del x.k (T B rl rx rvx rr) f'' with
                      | none => simp [hd] at h
                      | some s =>
                        simp only [hd] at h
                        rw [hasRedRedRoot_balRight_of_red hl_nr h, isRed_del hr_cbh hd]
                  · simp only [hlt, hgt, ite_false] at h ⊢
                    rw [Sf_join_R_B] at h
                    simp only [Option.bind] at h
                    cases hj : Sf._join lr (T B rl rx rvx rr) 99999 with
                    | none => simp [hj] at h
                    | some s =>
                      simp only [hj, Option.some.injEq] at h; subst h
                      have hbh' : bh lr = bh (T B rl rx rvx rr) := by simp [bh] at hbh hbh_l ⊢; omega
                      have hs := isRed_join 99999 hlr_cbh hr_cbh hbh' hj
                      simp only [hasRedRedRoot]
                      rw [hs, (isRed_eq_false_iff_blackRoot ll).mpr hbll, Bool.false_or]

/-! ## 3. Bug Soundness (BS): PROVED unconditionally -/

/-- Bug soundness: on every valid RBT (of any size, without a fuel hypothesis), `member x = true`
implies `DeleteValid` fails on `Sb_miscolor_delete`. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  have hv' : isRBT x.t = true := hv
  intro hp
  apply hp
  simp only [SpecSb_miscolor_delete.prop_DeleteValid, implies, hv', ite_true, Sb_delete_eq_Sf_del]
  cases hd : Sf.del x.k x.t fuel with
  | none => rfl
  | some t' =>
    have hrr : hasRedRedRoot t' = true := (hasRedRedRoot_del hv hd).trans hm
    have hnr : noRedRed t' = false := noRedRed_false_of_hasRedRedRoot hrr
    simp [isRBT, hnr]

/-! ## 4. Fix Correctness (FC): RESTRICTED (`2 * Sf.size x.t < fuel`), REFUTED without it -/

/-- Fix correctness (restricted to the fuel bound of `Lib/Sf.lean`). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true)
    (hf : 2 * Sf.size x.t < fuel) : Pf x := by
  rw [Pf, SpecSf.prop_DeleteValid_valid hv hf x.k]
  simp [Holds]

/-! ### Refutation of FC without the fuel bound -/

/-- Complete all-black BST of height `n` occupying the `2^n - 1` integer keys `[lo, lo + 2^n - 1)`. -/
def fullBlack : Nat → Int → Tree
  | 0, _ => E
  | n + 1, lo =>
    let mid := lo + (2 ^ n : Nat) - 1
    T B (fullBlack n lo) mid 0 (fullBlack n (lo + (2 ^ n : Nat)))

theorem fullBlack_keys (n : Nat) :
    ∀ (lo : Int) (kv : Int × Int), kv ∈ toList (fullBlack n lo) →
      lo ≤ kv.1 ∧ kv.1 < lo + ((2 ^ n : Nat) : Int) - 1 := by
  induction n with
  | zero => intro lo kv h; simp [fullBlack, toList] at h
  | succ n ih =>
    intro lo kv h
    simp only [fullBlack, toList, List.append_assoc, List.singleton_append,
      List.mem_append, List.mem_cons] at h
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      rw [Nat.pow_succ]; push_cast; omega
    have hpos : (1 : Int) ≤ ((2 ^ n : Nat) : Int) := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    rcases h with hl | rfl | hr
    · obtain ⟨h1, h2⟩ := ih lo kv hl
      omega
    · omega
    · obtain ⟨h1, h2⟩ := ih (lo + (2 ^ n : Nat)) kv hr
      omega

theorem fullBlack_isBST (n : Nat) : ∀ lo : Int, isBST (fullBlack n lo) = true := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro lo
    refine (isBST_T_iff ..).mpr ⟨ih lo, ih _, ?_, ?_⟩
    · intro kv hkv
      exact (fullBlack_keys n lo kv hkv).2
    · intro kv hkv
      have h1 := (fullBlack_keys n (lo + (2 ^ n : Nat)) kv hkv).1
      omega

theorem fullBlack_cbh (n : Nat) :
    ∀ lo : Int, consistentBlackHeight (fullBlack n lo) = true ∧ bh (fullBlack n lo) = n := by
  induction n with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro lo
    obtain ⟨hl, hbl⟩ := ih lo
    obtain ⟨hr, hbr⟩ := ih (lo + (2 ^ n : Nat))
    exact ⟨(consistentBlackHeight_T_iff ..).mpr ⟨hl, hr, by omega⟩, by simp [fullBlack, bh, hbl]⟩

theorem fullBlack_noRedRed (n : Nat) :
    ∀ lo : Int, noRedRed (fullBlack n lo) = true ∧ blackRoot (fullBlack n lo) = true := by
  induction n with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro lo
    exact ⟨(noRedRed_T_B ..).mpr ⟨(ih lo).1, (ih _).1⟩, rfl⟩

/-- Searching strictly below `lo` in `fullBlack n lo` exhausts any fuel `f ≤ 2 * n`. -/
theorem del_fullBlack_none (n : Nat) :
    ∀ (k lo : Int) (f : Nat), k < lo → f ≤ 2 * n → Sf.del k (fullBlack n lo) f = none := by
  induction n with
  | zero =>
    intro k lo f _ hf
    have : f = 0 := by omega
    subst this; rfl
  | succ n ih =>
    intro k lo f hk hf
    cases f with
    | zero => rfl
    | succ f' =>
      have hpos : (1 : Int) ≤ ((2 ^ n : Nat) : Int) := by
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
      have hlt : k < lo + ((2 ^ n : Nat) : Int) - 1 := by omega
      simp only [fullBlack, Sf.del, hlt, ite_true]
      cases f' with
      | zero => rfl
      | succ f'' =>
        cases n with
        | zero =>
          have : f'' = 0 := by omega
          subst this
          simp [fullBlack, Sf.delLeft, Sf.del]
        | succ m =>
          have hrec := ih k lo f'' hk (by omega)
          simp only [fullBlack] at hrec ⊢
          simp only [Sf.delLeft, Bind.bind, Option.bind, hrec]

/-- Parametric family of valid RBTs with two red children over `fullBlack n` subtrees. -/
def fcInput (n : Nat) : Input :=
  let s : Int := (2 ^ n : Nat)
  { t := T B
      (T R (fullBlack n 0) (s - 1) 0 (fullBlack n s))
      (2 * s - 1) 0
      (T R (fullBlack n (2 * s)) (3 * s - 1) 0 (fullBlack n (3 * s)))
    k := -1 }

theorem fcInput_valid (n : Nat) : Valid (fcInput n) := by
  dsimp only [Valid, fcInput]
  let s : Int := (2 ^ n : Nat)
  change isRBT (T B
      (T R (fullBlack n 0) (s - 1) 0 (fullBlack n s))
      (2 * s - 1) 0
      (T R (fullBlack n (2 * s)) (3 * s - 1) 0 (fullBlack n (3 * s)))) = true
  have hpos : (1 : Int) ≤ s := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rw [isRBT_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- isBST
    rw [isBST_T_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isBST_T_iff]
      refine ⟨fullBlack_isBST n 0, fullBlack_isBST n s, ?_, ?_⟩
      · intro kv hkv; have := fullBlack_keys n 0 kv hkv; omega
      · intro kv hkv; have := fullBlack_keys n s kv hkv; omega
    · rw [isBST_T_iff]
      refine ⟨fullBlack_isBST n (2 * s), fullBlack_isBST n (3 * s), ?_, ?_⟩
      · intro kv hkv; have := fullBlack_keys n (2 * s) kv hkv; omega
      · intro kv hkv; have := fullBlack_keys n (3 * s) kv hkv; omega
    · intro kv hkv
      simp only [toList, List.append_assoc, List.singleton_append,
        List.mem_append, List.mem_cons] at hkv
      rcases hkv with h | rfl | h
      · have := fullBlack_keys n 0 kv h; omega
      · omega
      · have := fullBlack_keys n s kv h; omega
    · intro kv hkv
      simp only [toList, List.append_assoc, List.singleton_append,
        List.mem_append, List.mem_cons] at hkv
      rcases hkv with h | rfl | h
      · have := fullBlack_keys n (2 * s) kv h; omega
      · omega
      · have := fullBlack_keys n (3 * s) kv h; omega
  · -- consistentBlackHeight
    rw [consistentBlackHeight_T_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [consistentBlackHeight_T_iff]
      exact ⟨(fullBlack_cbh n 0).1, (fullBlack_cbh n s).1,
        by rw [(fullBlack_cbh n 0).2, (fullBlack_cbh n s).2]⟩
    · rw [consistentBlackHeight_T_iff]
      exact ⟨(fullBlack_cbh n (2 * s)).1, (fullBlack_cbh n (3 * s)).1,
        by rw [(fullBlack_cbh n (2 * s)).2, (fullBlack_cbh n (3 * s)).2]⟩
    · simp only [bh, (fullBlack_cbh n 0).2, (fullBlack_cbh n (2 * s)).2]
  · -- noRedRed
    rw [noRedRed_T_B, noRedRed_T_R, noRedRed_T_R]
    exact ⟨⟨(fullBlack_noRedRed n 0).2, (fullBlack_noRedRed n s).2,
        (fullBlack_noRedRed n 0).1, (fullBlack_noRedRed n s).1⟩,
      ⟨(fullBlack_noRedRed n (2 * s)).2, (fullBlack_noRedRed n (3 * s)).2,
        (fullBlack_noRedRed n (2 * s)).1, (fullBlack_noRedRed n (3 * s)).1⟩⟩

theorem fcInput_member (n : Nat) : member (fcInput n) = true := rfl

theorem fcInput_del_none (n : Nat) {f : Nat} (hf : f + 4 ≤ 2 * (n + 1) + 4) :
    Sf.del (fcInput (n + 1)).k (fcInput (n + 1)).t (f + 4) = none := by
  dsimp only [fcInput]
  have hpos : (1 : Int) ≤ ((2 ^ (n + 1) : Nat) : Int) := by
    have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    omega
  have hlt1 : (-1 : Int) < 2 * ((2 ^ (n + 1) : Nat) : Int) - 1 := by omega
  have hlt2 : (-1 : Int) < ((2 ^ (n + 1) : Nat) : Int) - 1 := by omega
  have hrec : Sf.del (-1) (fullBlack (n + 1) 0) f = none :=
    del_fullBlack_none (n + 1) (-1) 0 f (by omega) (by omega)
  simp only [Sf.del, hlt1, ite_true, Sf.delLeft, hlt2, Bind.bind, Option.bind]
  simp only [fullBlack] at hrec ⊢
  simp only [hrec]

/-- Concrete symbolic witness at `n = fuel / 2 = 50000`. -/
def fcWitness : Input := fcInput (fuel / 2)

theorem fcWitness_valid : Valid fcWitness := fcInput_valid (fuel / 2)

theorem fcWitness_member : member fcWitness = true := fcInput_member (fuel / 2)

theorem fcWitness_del_none : Sf.del fcWitness.k fcWitness.t fuel = none := by
  have h1 : fuel = 99996 + 4 := rfl
  have h2 : fuel / 2 = 49999 + 1 := rfl
  change Sf.del (fcInput (fuel / 2)).k (fcInput (fuel / 2)).t fuel = none
  rw [h2, h1]
  exact fcInput_del_none 49999 (by omega)

theorem not_Pf_of_del_none {x : Input} (hv : Valid x) (hd : Sf.del x.k x.t fuel = none) :
    ¬ Pf x := by
  have hv' : isRBT x.t = true := hv
  intro hp
  apply hp
  simp [SpecSf.prop_DeleteValid, implies, hv', Sf.delete, hd]

/-- Without the fuel bound, FC is refuted (`Sf.delete` returns `none`). -/
theorem fix_correctness_refuted_without_fuel :
    ∃ x : Input, Valid x ∧ member x = true ∧ ¬ Pf x :=
  ⟨fcWitness, fcWitness_valid, fcWitness_member,
    not_Pf_of_del_none fcWitness_valid fcWitness_del_none⟩

/-! ## 5. Fix Soundness (FS): REFUTED -/

/-- Smallest FS counterexample (1 node): `del 1 (T B E 0 0 E)` misses and returns `T R E 0 0 E`,
which is a valid RBT (`member = false`) whose root `Sf` blackens back to `T B E 0 0 E`. -/
def fsWitness : Input := { t := T B E 0 0 E, k := 1 }

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧
      Sb_miscolor_delete.delete fsWitness.k fsWitness.t ≠ Sf.delete fsWitness.k fsWitness.t := by
  unfold Valid
  decide

/-! ## 6. FS Quantified: projection `α` and factoring lemma (unconditional) -/

/-- Projection `α`: in-order bindings and `isRBT` validity of the output tree. -/
def alpha : Option Tree → Option (List (Int × Int) × Bool)
  | none => none
  | some t' => some (toList t', isRBT t')

/-- `DeleteValid` expressed as a single predicate of the input tree and the operation's output. -/
def POut (t : Tree) (o : Option Tree) : Prop :=
  Holds (isRBT t -=> match o with | none => false | some t' => isRBT t')

theorem P_iff_POut (x : Input) : P x ↔ POut x.t (Sb_miscolor_delete.delete x.k x.t) := Iff.rfl

theorem Pf_iff_POut (x : Input) : Pf x ↔ POut x.t (Sf.delete x.k x.t) := Iff.rfl

/-- Factoring lemma: `POut` reads the output tree only through `alpha`. -/
theorem POut_congr_alpha {t : Tree} {o1 o2 : Option Tree} (h : alpha o1 = alpha o2) :
    POut t o1 ↔ POut t o2 := by
  cases o1 <;> cases o2 <;> simp_all [alpha, POut]

/-- Projected fix soundness: on every valid non-member (unconditionally, no fuel bound and no
`Sf` correctness theorems), `Sb` and `Sf` agree under `alpha`. -/
theorem fix_soundness_alpha (x : Input) (hv : Valid x) (hm : member x = false) :
    alpha (Sb_miscolor_delete.delete x.k x.t) = alpha (Sf.delete x.k x.t) := by
  rw [fix_refinement, Sb_delete_eq_Sf_del]
  cases hd : Sf.del x.k x.t fuel with
  | none => rfl
  | some t' =>
    have hrr : hasRedRedRoot t' = false := (hasRedRedRoot_del hv hd).trans hm
    have hisrbt : isRBT (Sf.blacken t') = isRBT t' := by
      simp [isRBT, Sf.isBST_blacken, consistentBlackHeight_blacken_eq,
        noRedRed_blacken_eq_of_hasRedRedRoot_false hrr]
    simp [alpha, Sf.toList_blacken, hisrbt]

/-- Corollary: on every valid non-member (unconditionally), `P x ↔ Pf x`. -/
theorem fix_soundness_P (x : Input) (hv : Valid x) (hm : member x = false) : P x ↔ Pf x := by
  rw [P_iff_POut, Pf_iff_POut]
  exact POut_congr_alpha (fix_soundness_alpha x hv hm)

/-! ## 7. FS Quantified: exact pure-input footprint `r` -/

/-- Exact pure-input footprint: `r(x)` holds iff `missOrRedAlongPath x.k x.t = false`, i.e.
`x.t` is empty or the BST search for `x.k` hits `x.k` with no red node in its static deletion
neighborhood. -/
def footprint (x : Input) : Bool := !missOrRedAlongPath x.k x.t

/-- Footprint soundness (unconditional, no fuel bound and no `Sf` correctness theorems):
inside `r`, `Sb` and `Sf` produce the exact same tree. -/
theorem footprint_sound (x : Input) (hv : Valid x) (hr : footprint x = true) :
    Sb_miscolor_delete.delete x.k x.t = Sf.delete x.k x.t := by
  have hcbh : consistentBlackHeight x.t = true := ((isRBT_iff x.t).mp hv).2.1
  have hmiss : missOrRedAlongPath x.k x.t = false := by
    simpa [footprint] using hr
  rw [fix_refinement, Sb_delete_eq_Sf_del]
  cases hd : Sf.del x.k x.t fuel with
  | none => rfl
  | some t' =>
    have hred : isRed t' = false := (isRed_del hcbh hd).trans hmiss
    simp [(isRed_eq_false_iff_blacken_eq t').mp hred]

/-- Footprint exactness (under the fuel bound so `del` succeeds): outside `r`, `Sb` returns a
red-rooted tree and `Sf` blackens it, so `Sb ≠ Sf`. -/
theorem footprint_exact (x : Input) (hv : Valid x) (hf : 2 * Sf.size x.t < fuel)
    (hr : footprint x = false) :
    Sb_miscolor_delete.delete x.k x.t ≠ Sf.delete x.k x.t := by
  obtain ⟨_, hcbh, hnr⟩ := (isRBT_iff x.t).mp hv
  obtain ⟨t', hd, _, _, _⟩ := Sf.del_inv x.k fuel hf (by omega) hcbh hnr
  have hmiss : missOrRedAlongPath x.k x.t = true := by
    simpa [footprint] using hr
  have hred : isRed t' = true := (isRed_del hcbh hd).trans hmiss
  rw [fix_refinement, Sb_delete_eq_Sf_del, hd]
  intro heq
  simp only [Option.map_some, Option.some.injEq] at heq
  have hfalse : isRed t' = false := (isRed_eq_false_iff_blacken_eq t').mpr heq.symm
  rw [hred] at hfalse
  cases hfalse

theorem fcInput_footprint (n : Nat) : footprint (fcInput n) = false := by
  dsimp only [footprint, fcInput]
  have hpos : (1 : Int) ≤ ((2 ^ n : Nat) : Int) := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have hlt : (-1 : Int) < 2 * ((2 ^ n : Nat) : Int) - 1 := by omega
  simp only [missOrRedAlongPath, hlt, ite_true, Bool.not_true]

/-- Without the fuel bound, `footprint_exact` is refuted (`fcWitness` exhausts fuel so both
return `none`). -/
theorem footprint_exact_refuted_without_fuel :
    ∃ x : Input, Valid x ∧ footprint x = false ∧
      Sb_miscolor_delete.delete x.k x.t = Sf.delete x.k x.t := by
  refine ⟨fcWitness, fcWitness_valid, fcInput_footprint (fuel / 2), ?_⟩
  rw [fix_refinement, Sb_delete_eq_Sf_del, fcWitness_del_none]; rfl

/-- `b ⊆ ¬r`: every member lies outside the footprint (holds for all inputs, even without `Valid`). -/
theorem not_footprint_of_member (x : Input) (hm : member x = true) : footprint x = false := by
  cases x with
  | mk t k =>
    simp only [footprint, Bool.not_eq_false']
    cases t with
    | E => simp [member] at hm
    | T c l y vy r =>
      cases c with
      | R => simp [member] at hm
      | B =>
        cases l with
        | E =>
          cases r with
          | E => simp [member] at hm
          | T cr rl rx rvx rr =>
            cases cr with
            | B => simp [member] at hm
            | R =>
              cases rl with
              | E =>
                cases rr with
                | E =>
                  simp only [member, Bool.and_eq_true, bne_iff_ne] at hm
                  simp only [missOrRedAlongPath]
                  split
                  · rfl
                  · split
                    · rfl
                    · next h1 h2 => exact absurd (by omega) hm.2
                | T _ _ _ _ _ => simp [member] at hm
              | T _ _ _ _ _ => simp [member] at hm
        | T cl ll lx lvx lr =>
          cases cl with
          | B =>
            cases r with
            | E => simp [member] at hm
            | T cr rl rx rvx rr =>
              cases cr with
              | B => simp [member] at hm
              | R =>
                simp only [missOrRedAlongPath]
                split
                · simp [isRed]
                · split
                  · rfl
                  · simp [redNearLeftSpine]
          | R =>
            cases r with
            | E =>
              cases ll with
              | E =>
                cases lr with
                | E =>
                  simp only [member, Bool.and_eq_true, bne_iff_ne] at hm
                  simp only [missOrRedAlongPath]
                  split
                  · rfl
                  · split
                    · rfl
                    · next h1 h2 => exact absurd (by omega) hm.2
                | T _ _ _ _ _ => simp [member] at hm
              | T _ _ _ _ _ => simp [member] at hm
            | T cr rl rx rvx rr =>
              cases cr with
              | R =>
                simp only [missOrRedAlongPath]
                split
                · rfl
                · split
                  · rfl
                  · simp [redNearRightSpine]
              | B =>
                simp only [missOrRedAlongPath]
                split
                · rfl
                · split
                  · simp [isRed]
                  · simp [redNearRightSpine]

/-- `¬r ⊄ b`: `fsWitness` is outside the footprint yet not a member. -/
theorem not_footprint_not_member :
    Valid fsWitness ∧ footprint fsWitness = false ∧ member fsWitness = false := by
  unfold Valid
  decide

/-- Decomposition of `¬r \ b`: every valid non-member outside the footprint (within fuel) passes
`P` and `Pf`, so `¬r \ b` is 100% collateral root-color change (0% predicate incompleteness). -/
theorem collateral_passes_P (x : Input) (hv : Valid x) (hf : 2 * Sf.size x.t < fuel)
    (_hr : footprint x = false) (hm : member x = false) : P x ∧ Pf x := by
  have hpf : Pf x := by
    rw [Pf, SpecSf.prop_DeleteValid_valid hv hf x.k]
    simp [Holds]
  exact ⟨(fix_soundness_P x hv hm).mpr hpf, hpf⟩

end RBT.Claims.miscolor_delete
