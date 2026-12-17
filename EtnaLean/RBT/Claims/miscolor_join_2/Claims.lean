import EtnaLean.RBT.Claims.miscolor_join_2.Pred
import EtnaLean.RBT.Lib.Tree
import EtnaLean.RBT.Lib.Sf
/-!
# Bug-quantification claims for `RBT/miscolor_join_2`

S = `delete x.k x.t`; `Sb = RBT.Sb_miscolor_join_2.delete`, `Sf = RBT.Sf.delete`.
Valid = `isRBT x.t = true`; P = `DeleteValid`; b = `member` (`Pred.lean`).

Summary:
- **BS** (`bug_soundness`): PROVED unconditionally (no fuel bound, no `Lib.Sf`).
- **FC** (`fix_correctness`): RESTRICTED to `2 * Sf.size x.t < fuel`; REFUTED without it
  (`fix_correctness_refuted_without_fuel`, symbolic `fullBlack` witness).
- **FS** (`fix_soundness_refuted`): REFUTED (minimal 4-node witness `fsWitness`, checked by `decide`).
- **FS quantified (projection α)**: `alpha o = o.map (fun t' => (toList t', isRBT t'))`,
  PROVED unconditionally (`fix_soundness_alpha`, no fuel bound, no `Lib.Sf`), with factoring lemma
  (`P_out_congr_alpha`, `P_iff_P_out`, `Pf_iff_P_out`) and corollary `fix_soundness_P`.
- **FS quantified (exact footprint r)**: pure input condition `r_fp x := failsBelowRoot x.k x.t = false`.
  Sound direction (`footprint_sound`) PROVED unconditionally; exact direction (`footprint_exact`)
  RESTRICTED to `2 * Sf.size x.t < fuel` and REFUTED without it
  (`footprint_exact_refuted_without_fuel`). Every member is in `¬r` (`not_r_of_member`), and
  `¬r ∖ b` (`collateral_iff`) consists solely of root black-black deletions with no red
  grandchildren whose output differs only in the colors of the root's two children.
-/

namespace RBT.Claims.miscolor_join_2
open RBT Color Tree RBT.SpecLib Etna

/-! ## Shared basic helpers (no `Lib.Sf` correctness theorems) -/

private theorem sb_blacken_eq (t : Tree) :
    RBT.Sb_miscolor_join_2.blacken t = RBT.Sf.blacken t := by
  cases t <;> rfl

private theorem sb_redden_eq (t : Tree) :
    RBT.Sb_miscolor_join_2.redden t = RBT.Sf.redden t := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> rfl

private theorem sb_balance_eq (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    RBT.Sb_miscolor_join_2.balance c l k v r = RBT.Sf.balance c l k v r := by
  unfold RBT.Sb_miscolor_join_2.balance RBT.Sf.balance
  split <;> split <;> first | rfl | grind

private theorem sb_balLeft_eq (l : Tree) (k v : Int) (r : Tree) :
    RBT.Sb_miscolor_join_2.balLeft l k v r = RBT.Sf.balLeft l k v r := by
  unfold RBT.Sb_miscolor_join_2.balLeft RBT.Sf.balLeft
  split <;> split
  all_goals try simp only [sb_balance_eq, sb_redden_eq]
  all_goals first | rfl | grind

private theorem sb_balRight_eq (l : Tree) (k v : Int) (r : Tree) :
    RBT.Sb_miscolor_join_2.balRight l k v r = RBT.Sf.balRight l k v r := by
  unfold RBT.Sb_miscolor_join_2.balRight RBT.Sf.balRight
  split <;> split
  all_goals try simp only [sb_balance_eq, sb_redden_eq]
  all_goals first | rfl | grind

private theorem isRed_iff_not_blackRoot (t : Tree) : isRed t = !blackRoot t := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> rfl

private theorem blackRoot_eq_true_of_isRed_false {t : Tree} (h : isRed t = false) :
    blackRoot t = true := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> simp [isRed, blackRoot] at h ⊢

private theorem topBlackRight_of_blackRoot {t : Tree} (h : blackRoot t = true) :
    topBlackRight t = t := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c with
    | B => rfl
    | R => simp [blackRoot] at h

private theorem topBlackLeft_of_blackRoot {t : Tree} (h : blackRoot t = true) :
    topBlackLeft t = t := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c with
    | B => rfl
    | R => simp [blackRoot] at h

private theorem eq_E_of_bh_zero_of_blackRoot {t : Tree} (hbh : bh t = 0) (hb : blackRoot t = true) :
    t = E := by
  cases t with
  | E => rfl
  | T c l _ _ _ =>
    cases c with
    | R => simp [blackRoot] at hb
    | B => simp [bh] at hbh

private theorem sf_delete_root (c : Color) (l : Tree) (y vy : Int) (r : Tree) :
    RBT.Sf.delete y (T c l y vy r) =
      match RBT.Sf._join l r fuel with
      | none => none
      | some j => some (RBT.Sf.blacken j) := by
  have hfuel : fuel = (fuel - 1) + 1 := rfl
  unfold RBT.Sf.delete
  rw [hfuel]
  simp only [RBT.Sf.del, Int.lt_irrefl, ite_false, RBT.Sf.join, Option.bind_eq_bind]
  rw [← hfuel]
  cases RBT.Sf._join l r fuel <;> rfl

private theorem sb_delete_root (c : Color) (l : Tree) (y vy : Int) (r : Tree) :
    RBT.Sb_miscolor_join_2.delete y (T c l y vy r) =
      match RBT.Sb_miscolor_join_2._join l r fuel with
      | none => none
      | some j => some (RBT.Sb_miscolor_join_2.blacken j) := by
  have hfuel : fuel = (fuel - 1) + 1 := rfl
  unfold RBT.Sb_miscolor_join_2.delete
  rw [hfuel]
  simp only [RBT.Sb_miscolor_join_2.del, Int.lt_irrefl, ite_false,
    RBT.Sb_miscolor_join_2.join, Option.bind_eq_bind]
  rw [← hfuel]
  cases RBT.Sb_miscolor_join_2._join l r fuel <;> rfl

/-- Behavior of `Sf.balLeft` when the right child is `T B bc ck cv d` with `isRed bc = false`:
always succeeds, root is red iff `isRed a || isRed d`, and whenever the root is red both its
children are black. -/
private theorem balLeft_TB_nonRed (a : Tree) (ak av : Int) {bc : Tree} (hbc : isRed bc = false)
    (ck cv : Int) (d : Tree) :
    ∃ o, RBT.Sf.balLeft a ak av (T B bc ck cv d) = some o ∧
      isRed o = (isRed a || isRed d) ∧
      (∀ o1 ok ov o2, o = T R o1 ok ov o2 → isRed o1 = false ∧ isRed o2 = false) := by
  cases a with
  | T ca a1 a2 a3 a4 =>
    cases ca with
    | R =>
      exact ⟨_, rfl, rfl, fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
    | B =>
      cases bc with
      | T cbc _ _ _ _ =>
        cases cbc with
        | R => simp [isRed] at hbc
        | B =>
          cases d with
          | E => exact ⟨_, rfl, rfl, fun _ _ _ _ h => by cases h⟩
          | T cd _ _ _ _ => cases cd <;> exact ⟨_, rfl, rfl, fun _ _ _ _ h => by cases h <;> exact ⟨rfl, rfl⟩⟩
      | E =>
        cases d with
        | E => exact ⟨_, rfl, rfl, fun _ _ _ _ h => by cases h⟩
        | T cd _ _ _ _ => cases cd <;> exact ⟨_, rfl, rfl, fun _ _ _ _ h => by cases h <;> exact ⟨rfl, rfl⟩⟩
  | E =>
    cases bc with
    | T cbc _ _ _ _ =>
      cases cbc with
      | R => simp [isRed] at hbc
      | B =>
        cases d with
        | E => exact ⟨_, rfl, rfl, fun _ _ _ _ h => by cases h⟩
        | T cd _ _ _ _ => cases cd <;> exact ⟨_, rfl, rfl, fun _ _ _ _ h => by cases h <;> exact ⟨rfl, rfl⟩⟩
    | E =>
      cases d with
      | E => exact ⟨_, rfl, rfl, fun _ _ _ _ h => by cases h⟩
      | T cd _ _ _ _ => cases cd <;> exact ⟨_, rfl, rfl, fun _ _ _ _ h => by cases h <;> exact ⟨rfl, rfl⟩⟩

/-- Spine-redness lemma for `Sf._join`: on equal-black-height consistent trees, whenever `_join`
succeeds its root is red iff `hasRedNearRightSpine t1 || hasRedNearLeftSpine t2`. -/
private theorem sf_join_isRed : ∀ (f : Nat) {t1 t2 j : Tree},
    consistentBlackHeight t1 = true → consistentBlackHeight t2 = true →
    bh t1 = bh t2 → RBT.Sf._join t1 t2 f = some j →
    isRed j = (hasRedNearRightSpine t1 || hasRedNearLeftSpine t2)
  | 0, _, _, _, _, _, _, hj => by cases hj
  | f' + 1, t1, t2, j, h1, h2, hbh, hj => by
    cases t1 with
    | E =>
      simp only [RBT.Sf._join, Option.some.injEq] at hj; subst hj
      cases t2 with
      | E => rfl
      | T c _ _ _ _ => cases c with | R => rfl | B => simp [bh] at hbh
    | T c1 a x vx b =>
      cases t2 with
      | E =>
        simp only [RBT.Sf._join, Option.some.injEq] at hj; subst hj
        cases c1 with | R => rfl | B => simp [bh] at hbh
      | T c2 c y vy d =>
        cases c1 <;> cases c2
        · simp only [RBT.Sf._join] at hj
          cases hbc : RBT.Sf._join b c f' with
          | none => simp [hbc] at hj
          | some bc =>
            simp only [hbc] at hj
            cases bc with
            | E => injection hj with h; subst h; rfl
            | T cbc _ _ _ _ => cases cbc <;> (injection hj with h; subst h; rfl)
        · simp only [RBT.Sf._join, Option.bind_eq_bind] at hj
          cases hbc : RBT.Sf._join b (T B c y vy d) f' with
          | none => simp [hbc] at hj
          | some t' => simp [hbc] at hj; subst hj; rfl
        · simp only [RBT.Sf._join, Option.bind_eq_bind] at hj
          cases hbc : RBT.Sf._join (T B a x vx b) c f' with
          | none => simp [hbc] at hj
          | some t' => simp [hbc] at hj; subst hj; simp [isRed, hasRedNearLeftSpine]
        · obtain ⟨_, hb, hab⟩ := (consistentBlackHeight_T_iff B a x vx b).mp h1
          obtain ⟨hc, _, _⟩ := (consistentBlackHeight_T_iff B c y vy d).mp h2
          have hbc_bh : bh b = bh c := by simp [bh] at hbh; omega
          simp only [RBT.Sf._join] at hj
          cases hbc : RBT.Sf._join b c f' with
          | none => simp [hbc] at hj
          | some bc =>
            simp only [hbc] at hj
            have hred := sf_join_isRed f' hb hc hbc_bh hbc
            cases bc with
            | T cbc b' z vz c' =>
              cases cbc with
              | R =>
                injection hj with h; subst h
                simp only [isRed] at hred
                simp only [isRed, hasRedNearRightSpine, hasRedNearLeftSpine]; grind
              | B =>
                simp only at hj
                obtain ⟨o, ho, hro, _⟩ := balLeft_TB_nonRed a x vx (bc := T B b' z vz c') rfl y vy d
                rw [ho] at hj; injection hj with h; subst h
                simp only [isRed] at hred
                simp only [hro, hasRedNearRightSpine, hasRedNearLeftSpine]; grind
            | E =>
              simp only at hj
              obtain ⟨o, ho, hro, _⟩ := balLeft_TB_nonRed a x vx (bc := E) rfl y vy d
              rw [ho] at hj; injection hj with h; subst h
              simp only [isRed] at hred
              simp only [hro, hasRedNearRightSpine, hasRedNearLeftSpine]; grind

/-- When neither facing spine has a nearby red node, `Sb._join` and `Sf._join` agree for any fuel. -/
private theorem sb_join_eq_sf_join_of_no_red : ∀ (f : Nat) {t1 t2 : Tree},
    consistentBlackHeight t1 = true → consistentBlackHeight t2 = true →
    bh t1 = bh t2 →
    hasRedNearRightSpine t1 = false → hasRedNearLeftSpine t2 = false →
    RBT.Sb_miscolor_join_2._join t1 t2 f = RBT.Sf._join t1 t2 f
  | 0, _, _, _, _, _, _, _ => rfl
  | f' + 1, t1, t2, h1, h2, hbh, hr1, hr2 => by
    cases t1 with
    | E => rfl
    | T c1 a x vx b =>
      cases c1 with
      | R => simp [hasRedNearRightSpine] at hr1
      | B =>
        cases t2 with
        | E => rfl
        | T c2 c y vy d =>
          cases c2 with
          | R => simp [hasRedNearLeftSpine] at hr2
          | B =>
            obtain ⟨_, hb, _⟩ := (consistentBlackHeight_T_iff B a x vx b).mp h1
            obtain ⟨hc, _, _⟩ := (consistentBlackHeight_T_iff B c y vy d).mp h2
            have hbc_bh : bh b = bh c := by simp [bh] at hbh; omega
            simp only [hasRedNearRightSpine, Bool.or_eq_false_iff] at hr1
            simp only [hasRedNearLeftSpine, Bool.or_eq_false_iff] at hr2
            have hrec := sb_join_eq_sf_join_of_no_red f' hb hc hbc_bh hr1.2 hr2.2
            simp only [RBT.Sb_miscolor_join_2._join, RBT.Sf._join, hrec]
            cases hbc : RBT.Sf._join b c f' with
            | none => rfl
            | some bc =>
              have hred := sf_join_isRed f' hb hc hbc_bh hbc
              rw [hr1.2, hr2.2] at hred
              cases bc with
              | E => exact sb_balLeft_eq ..
              | T cbc _ _ _ _ =>
                cases cbc with
                | R => simp [isRed] at hred
                | B => exact sb_balLeft_eq ..

/-- Black-black step of `sb_join_eq_sf_join`. -/
private theorem sb_join_eq_sf_join_BB (f : Nat) {a b c d : Tree} {x vx y vy : Int}
    (hb : consistentBlackHeight b = true) (hc : consistentBlackHeight c = true)
    (hbh : bh b = bh c)
    (hr1 : hasRedNearRightSpine b = false) (hr2 : hasRedNearLeftSpine c = false) :
    RBT.Sb_miscolor_join_2._join (T B a x vx b) (T B c y vy d) f =
      RBT.Sf._join (T B a x vx b) (T B c y vy d) f := by
  cases f with
  | zero => rfl
  | succ f' =>
    have hr := sb_join_eq_sf_join_of_no_red f' hb hc hbh hr1 hr2
    simp only [RBT.Sb_miscolor_join_2._join, RBT.Sf._join, hr]
    cases hbc : RBT.Sf._join b c f' with
    | none => rfl
    | some bc =>
      have hred := sf_join_isRed f' hb hc hbh hbc
      rw [hr1, hr2] at hred
      cases bc with
      | E => exact sb_balLeft_eq ..
      | T cbc _ _ _ _ =>
        cases cbc with
        | R => simp [isRed] at hred
        | B => exact sb_balLeft_eq ..

/-- Off `hasInnerRedBelowBlack`, `Sb._join` and `Sf._join` agree for any fuel. -/
private theorem sb_join_eq_sf_join (f : Nat) {t1 t2 : Tree}
    (h1 : consistentBlackHeight t1 = true) (h2 : consistentBlackHeight t2 = true)
    (hbh : bh t1 = bh t2) (c1 : noRedRed t1 = true) (c2 : noRedRed t2 = true)
    (hno : hasInnerRedBelowBlack t1 t2 = false) :
    RBT.Sb_miscolor_join_2._join t1 t2 f = RBT.Sf._join t1 t2 f := by
  cases f with
  | zero => rfl
  | succ f' =>
    cases t1 with
    | E => rfl
    | T col1 a x vx b =>
      cases t2 with
      | E => rfl
      | T col2 c y vy d =>
        cases col1 <;> cases col2
        · obtain ⟨_, hb, hab⟩ := (consistentBlackHeight_T_iff R a x vx b).mp h1
          obtain ⟨hc, _, _⟩ := (consistentBlackHeight_T_iff R c y vy d).mp h2
          obtain ⟨_, hbb, _, _⟩ := (noRedRed_T_R a x vx b).mp c1
          obtain ⟨hbc, _, _, _⟩ := (noRedRed_T_R c y vy d).mp c2
          have hbc_bh : bh b = bh c := by simp [bh] at hbh; omega
          have hrec : RBT.Sb_miscolor_join_2._join b c f' = RBT.Sf._join b c f' := by
            cases b with
            | E => cases f' <;> rfl
            | T cb1 b1 bk bv b2 =>
              cases cb1 with
              | R => simp [blackRoot] at hbb
              | B =>
                cases c with
                | E => cases f' <;> rfl
                | T cc1 c1 ck cv c2' =>
                  cases cc1 with
                  | R => simp [blackRoot] at hbc
                  | B =>
                    simp only [hasInnerRedBelowBlack, topBlackRight, topBlackLeft,
                      Bool.or_eq_false_iff] at hno
                    obtain ⟨_, hb2, _⟩ := (consistentBlackHeight_T_iff B b1 bk bv b2).mp hb
                    obtain ⟨hc1, _, _⟩ := (consistentBlackHeight_T_iff B c1 ck cv c2').mp hc
                    exact sb_join_eq_sf_join_BB f' hb2 hc1 (by simp [bh] at hbc_bh; omega) hno.1 hno.2
          simp only [RBT.Sb_miscolor_join_2._join, RBT.Sf._join, hrec]
          cases RBT.Sf._join b c f' with
          | none => rfl
          | some bc => cases bc with | E => rfl | T cbc _ _ _ _ => cases cbc <;> rfl
        · obtain ⟨_, hb, hab⟩ := (consistentBlackHeight_T_iff R a x vx b).mp h1
          obtain ⟨hc, _, _⟩ := (consistentBlackHeight_T_iff B c y vy d).mp h2
          obtain ⟨_, hbb, _, _⟩ := (noRedRed_T_R a x vx b).mp c1
          have hrec : RBT.Sb_miscolor_join_2._join b (T B c y vy d) f' =
              RBT.Sf._join b (T B c y vy d) f' := by
            cases b with
            | E => simp [bh] at hbh hab; omega
            | T cb1 b1 bk bv b2 =>
              cases cb1 with
              | R => simp [blackRoot] at hbb
              | B =>
                simp only [hasInnerRedBelowBlack, topBlackRight, topBlackLeft,
                  Bool.or_eq_false_iff] at hno
                obtain ⟨_, hb2, _⟩ := (consistentBlackHeight_T_iff B b1 bk bv b2).mp hb
                exact sb_join_eq_sf_join_BB f' hb2 hc (by simp [bh] at hbh hab; omega) hno.1 hno.2
          simp [RBT.Sb_miscolor_join_2._join, RBT.Sf._join, hrec]
        · obtain ⟨_, hb, _⟩ := (consistentBlackHeight_T_iff B a x vx b).mp h1
          obtain ⟨hc, _, _⟩ := (consistentBlackHeight_T_iff R c y vy d).mp h2
          obtain ⟨hbc, _, _, _⟩ := (noRedRed_T_R c y vy d).mp c2
          have hrec : RBT.Sb_miscolor_join_2._join (T B a x vx b) c f' =
              RBT.Sf._join (T B a x vx b) c f' := by
            cases c with
            | E => simp [bh] at hbh
            | T cc1 c1 ck cv c2' =>
              cases cc1 with
              | R => simp [blackRoot] at hbc
              | B =>
                simp only [hasInnerRedBelowBlack, topBlackRight, topBlackLeft,
                  Bool.or_eq_false_iff] at hno
                obtain ⟨hc1, _, _⟩ := (consistentBlackHeight_T_iff B c1 ck cv c2').mp hc
                exact sb_join_eq_sf_join_BB f' hb hc1 (by simp [bh] at hbh; omega) hno.1 hno.2
          simp [RBT.Sb_miscolor_join_2._join, RBT.Sf._join, hrec]
        · obtain ⟨_, hb, _⟩ := (consistentBlackHeight_T_iff B a x vx b).mp h1
          obtain ⟨hc, _, _⟩ := (consistentBlackHeight_T_iff B c y vy d).mp h2
          simp only [hasInnerRedBelowBlack, topBlackRight, topBlackLeft,
            Bool.or_eq_false_iff] at hno
          exact sb_join_eq_sf_join_BB (f' + 1) hb hc (by simp [bh] at hbh; omega) hno.1 hno.2

/-- When `hasInnerRedBelowBlack b c = false` and `Sf._join b c f = some (T R b' z vz c')`,
one of `b', c'` is red iff `innerPairFails b c = true`. -/
private theorem sf_join_red_children (f : Nat) {b c b' c' : Tree} {z vz : Int}
    (hb : consistentBlackHeight b = true) (hc : consistentBlackHeight c = true)
    (hbh : bh b = bh c) (cb : noRedRed b = true) (cc : noRedRed c = true)
    (hno : hasInnerRedBelowBlack b c = false)
    (hj : RBT.Sf._join b c f = some (T R b' z vz c')) :
    (isRed b' || isRed c') = innerPairFails b c := by
  cases f with
  | zero => cases hj
  | succ f' =>
    cases b with
    | E =>
      simp only [RBT.Sf._join, Option.some.injEq] at hj; subst hj
      obtain ⟨_, _, h12⟩ := (consistentBlackHeight_T_iff R b' z vz c').mp hc
      obtain ⟨hb', hc', _, _⟩ := (noRedRed_T_R b' z vz c').mp cc
      have he1 := eq_E_of_bh_zero_of_blackRoot (by simp [bh] at hbh; omega) hb'
      have he2 := eq_E_of_bh_zero_of_blackRoot (by simp [bh] at hbh; omega) hc'
      subst he1; subst he2; rfl
    | T col1 b1 bk bv b2 =>
      cases c with
      | E =>
        simp only [RBT.Sf._join, Option.some.injEq] at hj; cases hj
        obtain ⟨_, _, h12⟩ := (consistentBlackHeight_T_iff R b' z vz c').mp hb
        obtain ⟨hb', hc', _, _⟩ := (noRedRed_T_R b' z vz c').mp cb
        have he1 := eq_E_of_bh_zero_of_blackRoot (by simp [bh] at hbh; omega) hb'
        have he2 := eq_E_of_bh_zero_of_blackRoot (by simp [bh] at hbh; omega) hc'
        subst he1; subst he2; rfl
      | T col2 c1 ck cv c2 =>
        cases col1 <;> cases col2
        · simp only [RBT.Sf._join] at hj
          cases h2' : RBT.Sf._join b2 c1 f' with
          | none => simp [h2'] at hj
          | some bc =>
            simp only [h2'] at hj
            cases bc with
            | E =>
              simp only [Option.some.injEq] at hj; cases hj
              simp [isRed, innerPairFails, hasRedNearLeftSpine]
            | T cbc _ _ _ _ =>
              cases cbc <;>
                (simp only [Option.some.injEq] at hj; cases hj;
                 simp [isRed, innerPairFails, hasRedNearLeftSpine])
        · obtain ⟨_, hb2, hab⟩ := (consistentBlackHeight_T_iff R b1 bk bv b2).mp hb
          obtain ⟨hbb1, _, _, _⟩ := (noRedRed_T_R b1 bk bv b2).mp cb
          simp only [RBT.Sf._join, Option.bind_eq_bind] at hj
          cases h2' : RBT.Sf._join b2 (T B c1 ck cv c2) f' with
          | none => simp [h2'] at hj
          | some t' =>
            simp only [h2', Option.bind_some, Option.some.injEq] at hj; cases hj
            have hred := sf_join_isRed f' hb2 hc (by simp [bh] at hbh hab ⊢; omega) h2'
            have hnr1 : isRed b' = false := by rw [isRed_iff_not_blackRoot, hbb1]; rfl
            simp only [hnr1, Bool.false_or, hred, innerPairFails]
        · obtain ⟨hc1, _, _⟩ := (consistentBlackHeight_T_iff R c1 ck cv c2).mp hc
          obtain ⟨_, hbc2, _, _⟩ := (noRedRed_T_R c1 ck cv c2).mp cc
          simp only [RBT.Sf._join, Option.bind_eq_bind] at hj
          cases h2' : RBT.Sf._join (T B b1 bk bv b2) c1 f' with
          | none => simp [h2'] at hj
          | some t' =>
            simp only [h2', Option.bind_some, Option.some.injEq] at hj; cases hj
            have hred := sf_join_isRed f' hb hc1 (by simp [bh] at hbh ⊢; omega) h2'
            have hnr2 : isRed c' = false := by rw [isRed_iff_not_blackRoot, hbc2]; rfl
            simp only [hnr2, Bool.or_false, hred, innerPairFails]
        · obtain ⟨_, hb2, _⟩ := (consistentBlackHeight_T_iff B b1 bk bv b2).mp hb
          obtain ⟨hc1, _, _⟩ := (consistentBlackHeight_T_iff B c1 ck cv c2).mp hc
          have hbh2 : bh b2 = bh c1 := by simp [bh] at hbh; omega
          simp only [hasInnerRedBelowBlack, topBlackRight, topBlackLeft,
            Bool.or_eq_false_iff] at hno
          simp only [RBT.Sf._join] at hj
          cases h2' : RBT.Sf._join b2 c1 f' with
          | none => simp [h2'] at hj
          | some bc =>
            simp only [h2'] at hj
            have hred := sf_join_isRed f' hb2 hc1 hbh2 h2'
            rw [hno.1, hno.2] at hred
            cases bc with
            | E =>
              simp only at hj
              obtain ⟨o, ho, _, hch⟩ := balLeft_TB_nonRed b1 bk bv (bc := E) rfl ck cv c2
              rw [ho] at hj; injection hj with h; subst h
              obtain ⟨hb', hc'⟩ := hch b' z vz c' rfl
              simp [hb', hc', innerPairFails, hno.1, hno.2]
            | T cbc _ _ _ _ =>
              cases cbc with
              | R => simp [isRed] at hred
              | B =>
                simp only at hj
                obtain ⟨o, ho, _, hch⟩ := balLeft_TB_nonRed b1 bk bv (bc := T B _ _ _ _) rfl ck cv c2
                rw [ho] at hj; injection hj with h; subst h
                obtain ⟨hb', hc'⟩ := hch b' z vz c' rfl
                simp [hb', hc', innerPairFails, hno.1, hno.2]

private theorem innerPairFails_imp_innerRed {b c : Tree} (h : innerPairFails b c = true) :
    (hasRedNearRightSpine b || hasRedNearLeftSpine c) = true := by
  cases b with
  | E =>
    cases c with
    | E => simp [innerPairFails] at h
    | T cc _ _ _ _ => cases cc <;> simp [innerPairFails, hasRedNearLeftSpine] at h ⊢
  | T cb _ _ _ b_r =>
    cases cb with
    | R => simp [hasRedNearRightSpine]
    | B =>
      cases c with
      | E => simp [innerPairFails] at h
      | T cc c_l _ _ _ =>
        cases cc with
        | R => simp [hasRedNearLeftSpine]
        | B => simp only [innerPairFails, hasRedNearRightSpine, hasRedNearLeftSpine] at h ⊢; grind

private theorem failsAtRoot_imp_hasInnerRedBelowBlack {l r : Tree} (h : failsAtRoot l r = true) :
    hasInnerRedBelowBlack l r = true := by
  cases l with
  | E => exact h
  | T cl a _ _ b =>
    cases cl with
    | R => exact h
    | B =>
      cases r with
      | E => exact h
      | T cr c _ _ d =>
        cases cr with
        | R => exact h
        | B =>
          simp only [failsAtRoot] at h
          simp only [hasInnerRedBelowBlack, topBlackRight, topBlackLeft]
          cases hir : hasRedNearRightSpine b || hasRedNearLeftSpine c with
          | true => rfl
          | false =>
            rw [hir, Bool.and_false, Bool.false_or] at h
            have h1 := innerPairFails_imp_innerRed h
            rw [hir] at h1; cases h1

private theorem consistentBlackHeight_blacken_iff (t : Tree) :
    consistentBlackHeight (RBT.Sb_miscolor_join_2.blacken t) = consistentBlackHeight t := by
  cases t with
  | E => rfl
  | T c l k v r =>
    simp only [RBT.Sb_miscolor_join_2.blacken, consistentBlackHeight, blackHeightGo]

/-! ## Claim 1: Bug Soundness (BS) — PROVED unconditionally -/

/-- A black-black top join with no deeper miscolored join inside `(b, c)`. -/
private def isBBSimple (l r : Tree) : Prop :=
  ∃ a ak av b c ck cv d,
    l = T B a ak av b ∧ r = T B c ck cv d ∧ hasInnerRedBelowBlack b c = false

private theorem not_cbh_RR_join {a b' c' d : Tree} {ak av z vz ck cv : Int} {n : Nat}
    (ha : bh a = n) (hd : bh d = n)
    (hbad : consistentBlackHeight (T R b' z vz c') = false ∨ bh (T R b' z vz c') ≠ n) :
    consistentBlackHeight (T R (T R a ak av b') z vz (T R c' ck cv d)) = false := by
  cases h : consistentBlackHeight (T R (T R a ak av b') z vz (T R c' ck cv d)) with
  | false => rfl
  | true =>
    exfalso
    rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff,
      consistentBlackHeight_T_iff] at h
    obtain ⟨⟨_, hb', hab'⟩, ⟨hc', _, hc'd⟩, hlr'⟩ := h
    simp only [bh] at hlr'
    rcases hbad with hf | hne
    · have : consistentBlackHeight (T R b' z vz c') = true :=
        (consistentBlackHeight_T_iff R b' z vz c').mpr ⟨hb', hc', by omega⟩
      rw [this] at hf; cases hf
    · exact hne (by simp [bh]; omega)

/-- On equal-black-height valid subtrees with `hasInnerRedBelowBlack l r = true`, any `some j`
returned by `Sb._join` is red, either inconsistent or short in black height, and strictly
inconsistent unless `isBBSimple l r`. -/
private theorem sb_join_bad : ∀ (f : Nat) {l r j : Tree},
    consistentBlackHeight l = true → consistentBlackHeight r = true →
    bh l = bh r → noRedRed l = true → noRedRed r = true →
    hasInnerRedBelowBlack l r = true →
    RBT.Sb_miscolor_join_2._join l r f = some j →
    isRed j = true ∧ (consistentBlackHeight j = false ∨ bh j ≠ bh l) ∧
      (¬ isBBSimple l r → consistentBlackHeight j = false)
  | 0, _, _, _, _, _, _, _, _, _, hj => by cases hj
  | f' + 1, l, r, j, hl, hr, hbh, cl, cr, hbad, hj => by
    cases l with
    | E => simp [hasInnerRedBelowBlack, topBlackRight] at hbad
    | T col1 a ak av b =>
      cases r with
      | E => cases col1 <;> simp [hasInnerRedBelowBlack, topBlackRight, topBlackLeft] at hbad
      | T col2 c ck cv d =>
        cases col1 <;> cases col2
        · -- R, R
          obtain ⟨_, hb, hab⟩ := (consistentBlackHeight_T_iff R a ak av b).mp hl
          obtain ⟨hc, _, hcd⟩ := (consistentBlackHeight_T_iff R c ck cv d).mp hr
          obtain ⟨_, hbb, _, cb⟩ := (noRedRed_T_R a ak av b).mp cl
          obtain ⟨hbc, _, cc, _⟩ := (noRedRed_T_R c ck cv d).mp cr
          have hbh2 : bh b = bh c := by simp [bh] at hbh; omega
          have hbad2 : hasInnerRedBelowBlack b c = true := by
            unfold hasInnerRedBelowBlack at hbad ⊢
            rw [topBlackRight_of_blackRoot hbb, topBlackLeft_of_blackRoot hbc]; exact hbad
          simp only [RBT.Sb_miscolor_join_2._join] at hj
          cases h2' : RBT.Sb_miscolor_join_2._join b c f' with
          | none => simp [h2'] at hj
          | some bc =>
            simp only [h2'] at hj
            obtain ⟨hrbc, hbbc, _⟩ := sb_join_bad f' hb hc hbh2 cb cc hbad2 h2'
            cases bc with
            | E => simp [isRed] at hrbc
            | T cbc b' z vz c' =>
              cases cbc with
              | B => simp [isRed] at hrbc
              | R =>
                injection hj with h; subst h
                have hinc := not_cbh_RR_join (ak := ak) (av := av) (ck := ck) (cv := cv)
                  hab (show bh d = bh b by omega) hbbc
                exact ⟨rfl, Or.inl hinc, fun _ => hinc⟩
        · -- R, B
          obtain ⟨_, hb, hab⟩ := (consistentBlackHeight_T_iff R a ak av b).mp hl
          obtain ⟨_, hbb, _, cb⟩ := (noRedRed_T_R a ak av b).mp cl
          have hbh2 : bh b = bh (T B c ck cv d) := by simp [bh] at hbh hab ⊢; omega
          have hbad2 : hasInnerRedBelowBlack b (T B c ck cv d) = true := by
            unfold hasInnerRedBelowBlack at hbad ⊢
            rw [topBlackRight_of_blackRoot hbb]; exact hbad
          simp only [RBT.Sb_miscolor_join_2._join, Option.bind_eq_bind] at hj
          cases h2' : RBT.Sb_miscolor_join_2._join b (T B c ck cv d) f' with
          | none => simp [h2'] at hj
          | some t' =>
            simp only [h2', Option.bind_some, Option.some.injEq] at hj; subst hj
            obtain ⟨_, hbt', _⟩ := sb_join_bad f' hb hr hbh2 cb cr hbad2 h2'
            have hinc : consistentBlackHeight (T R a ak av t') = false := by
              cases hcbh : consistentBlackHeight (T R a ak av t') with
              | false => rfl
              | true =>
                exfalso
                obtain ⟨_, ht', hat'⟩ := (consistentBlackHeight_T_iff R a ak av t').mp hcbh
                rcases hbt' with ht_f | ht_ne
                · rw [ht'] at ht_f; cases ht_f
                · exact ht_ne (by omega)
            exact ⟨rfl, Or.inl hinc, fun _ => hinc⟩
        · -- B, R
          obtain ⟨hc, _, hcd⟩ := (consistentBlackHeight_T_iff R c ck cv d).mp hr
          obtain ⟨hbc, _, cc, _⟩ := (noRedRed_T_R c ck cv d).mp cr
          have hbh2 : bh (T B a ak av b) = bh c := by simp [bh] at hbh ⊢; omega
          have hbad2 : hasInnerRedBelowBlack (T B a ak av b) c = true := by
            unfold hasInnerRedBelowBlack at hbad ⊢
            rw [topBlackLeft_of_blackRoot hbc]; exact hbad
          simp only [RBT.Sb_miscolor_join_2._join, Option.bind_eq_bind] at hj
          cases h2' : RBT.Sb_miscolor_join_2._join (T B a ak av b) c f' with
          | none => simp [h2'] at hj
          | some t' =>
            simp only [h2', Option.bind_some, Option.some.injEq] at hj; subst hj
            obtain ⟨_, hbt', _⟩ := sb_join_bad f' hl hc hbh2 cl cc hbad2 h2'
            have hinc : consistentBlackHeight (T R t' ck cv d) = false := by
              cases hcbh : consistentBlackHeight (T R t' ck cv d) with
              | false => rfl
              | true =>
                exfalso
                obtain ⟨ht', _, ht'd⟩ := (consistentBlackHeight_T_iff R t' ck cv d).mp hcbh
                rcases hbt' with ht_f | ht_ne
                · rw [ht'] at ht_f; cases ht_f
                · exact ht_ne (by omega)
            exact ⟨rfl, Or.inl hinc, fun _ => hinc⟩
        · -- B, B
          obtain ⟨_, hb, hab⟩ := (consistentBlackHeight_T_iff B a ak av b).mp hl
          obtain ⟨hc, _, hcd⟩ := (consistentBlackHeight_T_iff B c ck cv d).mp hr
          obtain ⟨_, cb⟩ := (noRedRed_T_B a ak av b).mp cl
          obtain ⟨cc, _⟩ := (noRedRed_T_B c ck cv d).mp cr
          have hbh2 : bh b = bh c := by simp [bh] at hbh; omega
          simp only [hasInnerRedBelowBlack, topBlackRight, topBlackLeft] at hbad
          simp only [RBT.Sb_miscolor_join_2._join] at hj
          cases h2' : RBT.Sb_miscolor_join_2._join b c f' with
          | none => simp [h2'] at hj
          | some bc =>
            simp only [h2'] at hj
            cases hinner : hasInnerRedBelowBlack b c with
            | true =>
              obtain ⟨hrbc, hbbc, _⟩ := sb_join_bad f' hb hc hbh2 cb cc hinner h2'
              cases bc with
              | E => simp [isRed] at hrbc
              | T cbc b' z vz c' =>
                cases cbc with
                | B => simp [isRed] at hrbc
                | R =>
                  injection hj with h; subst h
                  have hinc := not_cbh_RR_join (ak := ak) (av := av) (ck := ck) (cv := cv)
                    hab (show bh d = bh b by omega) hbbc
                  exact ⟨rfl, Or.inl hinc, fun _ => hinc⟩
            | false =>
              rw [sb_join_eq_sf_join f' hb hc hbh2 cb cc hinner] at h2'
              have hrbc := sf_join_isRed f' hb hc hbh2 h2'
              rw [hbad] at hrbc
              cases bc with
              | E => simp [isRed] at hrbc
              | T cbc b' z vz c' =>
                cases cbc with
                | B => simp [isRed] at hrbc
                | R =>
                  injection hj with h; subst h
                  refine ⟨rfl, Or.inr (by simp [bh]), fun hns => ?_⟩
                  exact absurd ⟨a, ak, av, b, c, ck, cv, d, rfl, rfl, hinner⟩ hns

private def bhChild : Tree → Nat
  | E => 0
  | T _ l _ _ _ => bh l

/-- Propagation of the miscolored-join invariant violation up `Sb.del` / `delLeft` / `delRight`. -/
private theorem sb_del_bad (k : Int) : ∀ (t : Tree) (f : Nat) {t0 : Tree},
    consistentBlackHeight t = true → noRedRed t = true →
    failsBelowRoot k t = true →
    RBT.Sb_miscolor_join_2.del k t f = some t0 →
    isRed t0 = true ∧ (consistentBlackHeight t0 = false ∨ bh t0 ≠ bhChild t) ∧
      (∀ c l y vy r, t = T c l y vy r → k ≠ y → consistentBlackHeight t0 = false)
  | E, _, _, _, _, hbad, _ => by simp [failsBelowRoot] at hbad
  | T c l y vy r, f, t0, ht, ct, hbad, hd => by
    cases f with
    | zero => cases hd
    | succ f' =>
      obtain ⟨hl, hr, hlr⟩ := (consistentBlackHeight_T_iff c l y vy r).mp ht
      obtain ⟨cl, cr, _⟩ := (noRedRed_T_iff c l y vy r).mp ct
      simp only [failsBelowRoot] at hbad
      simp only [RBT.Sb_miscolor_join_2.del] at hd
      split at hbad
      · -- k < y (left)
        next hlt =>
          simp only [hlt, ite_true] at hd
          cases f' with
          | zero => cases hd
          | succ f'' =>
            cases l with
            | E => simp [failsBelowRoot] at hbad
            | T col1 l1 lk lv l2 =>
              cases col1 with
              | R =>
                simp only [RBT.Sb_miscolor_join_2.delLeft, Option.bind_eq_bind] at hd
                cases hdl : RBT.Sb_miscolor_join_2.del k (T R l1 lk lv l2) f'' with
                | none => simp [hdl] at hd
                | some l' =>
                  simp only [hdl, Option.bind_some, Option.some.injEq] at hd; subst hd
                  obtain ⟨_, hbl', _⟩ := sb_del_bad k (T R l1 lk lv l2) f'' hl cl hbad hdl
                  have hinc : consistentBlackHeight (T R l' y vy r) = false := by
                    cases hcbh : consistentBlackHeight (T R l' y vy r) with
                    | false => rfl
                    | true =>
                      exfalso
                      obtain ⟨hl', _, hl'r⟩ := (consistentBlackHeight_T_iff R l' y vy r).mp hcbh
                      simp only [bhChild, bh] at hbl' hlr
                      rcases hbl' with h_f | h_ne
                      · rw [hl'] at h_f; cases h_f
                      · exact h_ne (by omega)
                  exact ⟨rfl, Or.inl hinc, fun _ _ _ _ _ _ _ => hinc⟩
              | B =>
                simp only [RBT.Sb_miscolor_join_2.delLeft, Option.bind_eq_bind] at hd
                cases hdl : RBT.Sb_miscolor_join_2.del k (T B l1 lk lv l2) f'' with
                | none => simp [hdl] at hd
                | some l' =>
                  simp only [hdl, Option.bind_some] at hd
                  obtain ⟨hrl', hbl', _⟩ := sb_del_bad k (T B l1 lk lv l2) f'' hl cl hbad hdl
                  cases l' with
                  | E => simp [isRed] at hrl'
                  | T cl' a1 ak av a2 =>
                    cases cl' with
                    | B => simp [isRed] at hrl'
                    | R =>
                      simp only [RBT.Sb_miscolor_join_2.balLeft, Option.some.injEq] at hd; subst hd
                      have hinc : consistentBlackHeight (T R (T B a1 ak av a2) y vy r) = false := by
                        cases hcbh : consistentBlackHeight (T R (T B a1 ak av a2) y vy r) with
                        | false => rfl
                        | true =>
                          exfalso
                          rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff] at hcbh
                          obtain ⟨⟨ha1, ha2, ha12⟩, _, hbr⟩ := hcbh
                          simp only [bhChild, bh] at hbl' hlr hbr
                          rcases hbl' with h_f | h_ne
                          · have : consistentBlackHeight (T R a1 ak av a2) = true :=
                              (consistentBlackHeight_T_iff R a1 ak av a2).mpr ⟨ha1, ha2, ha12⟩
                            rw [this] at h_f; cases h_f
                          · exact h_ne (by omega)
                      exact ⟨rfl, Or.inl hinc, fun _ _ _ _ _ _ _ => hinc⟩
      · next hlt =>
        split at hbad
        · -- y < k (right)
          next hgt =>
            simp only [hlt, hgt, ite_false, ite_true] at hd
            cases f' with
            | zero => cases hd
            | succ f'' =>
              cases r with
              | E => simp [failsBelowRoot] at hbad
              | T col2 r1 rk rv r2 =>
                cases col2 with
                | R =>
                  simp only [RBT.Sb_miscolor_join_2.delRight, Option.bind_eq_bind] at hd
                  cases hdr : RBT.Sb_miscolor_join_2.del k (T R r1 rk rv r2) f'' with
                  | none => simp [hdr] at hd
                  | some r' =>
                    simp only [hdr, Option.bind_some, Option.some.injEq] at hd; subst hd
                    obtain ⟨_, hbr', _⟩ := sb_del_bad k (T R r1 rk rv r2) f'' hr cr hbad hdr
                    have hinc : consistentBlackHeight (T R l y vy r') = false := by
                      cases hcbh : consistentBlackHeight (T R l y vy r') with
                      | false => rfl
                      | true =>
                        exfalso
                        obtain ⟨_, hr', hlr'⟩ := (consistentBlackHeight_T_iff R l y vy r').mp hcbh
                        simp only [bhChild, bh] at hbr' hlr
                        rcases hbr' with h_f | h_ne
                        · rw [hr'] at h_f; cases h_f
                        · exact h_ne (by omega)
                    exact ⟨rfl, Or.inl hinc, fun _ _ _ _ _ _ _ => hinc⟩
                | B =>
                  simp only [RBT.Sb_miscolor_join_2.delRight, Option.bind_eq_bind] at hd
                  cases hdr : RBT.Sb_miscolor_join_2.del k (T B r1 rk rv r2) f'' with
                  | none => simp [hdr] at hd
                  | some r' =>
                    simp only [hdr, Option.bind_some] at hd
                    obtain ⟨hrr', hbr', _⟩ := sb_del_bad k (T B r1 rk rv r2) f'' hr cr hbad hdr
                    cases r' with
                    | E => simp [isRed] at hrr'
                    | T cr' b1 bk bv b2 =>
                      cases cr' with
                      | B => simp [isRed] at hrr'
                      | R =>
                        simp only [RBT.Sb_miscolor_join_2.balRight, Option.some.injEq] at hd; subst hd
                        have hinc : consistentBlackHeight (T R l y vy (T B b1 bk bv b2)) = false := by
                          cases hcbh : consistentBlackHeight (T R l y vy (T B b1 bk bv b2)) with
                          | false => rfl
                          | true =>
                            exfalso
                            rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff] at hcbh
                            obtain ⟨_, ⟨hb1, hb2, hb12⟩, hbl⟩ := hcbh
                            simp only [bhChild, bh] at hbr' hlr hbl
                            rcases hbr' with h_f | h_ne
                            · have : consistentBlackHeight (T R b1 bk bv b2) = true :=
                                (consistentBlackHeight_T_iff R b1 bk bv b2).mpr ⟨hb1, hb2, hb12⟩
                              rw [this] at h_f; cases h_f
                            · exact h_ne (by omega)
                        exact ⟨rfl, Or.inl hinc, fun _ _ _ _ _ _ _ => hinc⟩
        · -- k = y (found)
          next hgt =>
            have hky : k = y := by omega
            simp only [hlt, hgt, ite_false, RBT.Sb_miscolor_join_2.join] at hd
            obtain ⟨hr0, hb0, _⟩ := sb_join_bad fuel hl hr hlr cl cr hbad hd
            refine ⟨hr0, hb0, fun _ _ y' _ _ heq hne => ?_⟩
            injection heq with _ _ hy
            exact absurd (hky.trans hy) hne

/-- **Bug soundness (BS)**: PROVED unconditionally (no fuel bound, no `Lib.Sf` correctness). -/
theorem bug_soundness : ∀ x : Input, Valid x → member x = true → ¬ P x := by
  intro x hvalid hmem hP
  unfold Valid at hvalid
  apply hP
  simp only [RBT.SpecSb_miscolor_join_2.prop_DeleteValid, implies, hvalid, ite_true]
  cases hdel : RBT.Sb_miscolor_join_2.delete x.k x.t with
  | none => rfl
  | some t' =>
    congr 1
    simp only [RBT.Sb_miscolor_join_2.delete, Option.bind_eq_bind] at hdel
    cases hd : RBT.Sb_miscolor_join_2.del x.k x.t fuel with
    | none => simp [hd] at hdel
    | some t0 =>
      simp only [hd, Option.bind_some, Option.some.injEq] at hdel; subst hdel
      obtain ⟨_, ht, ct⟩ := (isRBT_iff x.t).mp hvalid
      cases hx : x.t with
      | E => simp [member, hx] at hmem
      | T c l y vy r =>
        rw [hx] at hd ht ct
        simp only [member, hx] at hmem
        by_cases hlt : x.k < y
        · simp only [hlt, ite_true] at hmem
          have hfbr : failsBelowRoot x.k (T c l y vy r) = true := by
            simp [failsBelowRoot, hlt, hmem]
          obtain ⟨_, _, hinc⟩ := sb_del_bad x.k (T c l y vy r) fuel ht ct hfbr hd
          have hcf := hinc c l y vy r rfl (by omega)
          simp [isRBT, consistentBlackHeight_blacken_iff, hcf]
        · by_cases hgt : y < x.k
          · simp only [hlt, hgt, ite_false, ite_true] at hmem
            have hfbr : failsBelowRoot x.k (T c l y vy r) = true := by
              simp [failsBelowRoot, hlt, hgt, hmem]
            obtain ⟨_, _, hinc⟩ := sb_del_bad x.k (T c l y vy r) fuel ht ct hfbr hd
            have hcf := hinc c l y vy r rfl (by omega)
            simp [isRBT, consistentBlackHeight_blacken_iff, hcf]
          · simp only [hlt, hgt, ite_false] at hmem
            have hfuel : fuel = (fuel - 1) + 1 := rfl
            rw [hfuel] at hd
            simp only [RBT.Sb_miscolor_join_2.del, hlt, hgt, ite_false,
              RBT.Sb_miscolor_join_2.join] at hd
            obtain ⟨hl, hr, hlr⟩ := (consistentBlackHeight_T_iff c l y vy r).mp ht
            obtain ⟨cl, cr, _⟩ := (noRedRed_T_iff c l y vy r).mp ct
            have hbad := failsAtRoot_imp_hasInnerRedBelowBlack hmem
            by_cases hsimp : isBBSimple l r
            · obtain ⟨a, ak, av, b, c', ck, cv, d, rfl, rfl, hbc_no⟩ := hsimp
              obtain ⟨_, hb, _⟩ := (consistentBlackHeight_T_iff B a ak av b).mp hl
              obtain ⟨hc', _, _⟩ := (consistentBlackHeight_T_iff B c' ck cv d).mp hr
              obtain ⟨_, cb⟩ := (noRedRed_T_B a ak av b).mp cl
              obtain ⟨cc', _⟩ := (noRedRed_T_B c' ck cv d).mp cr
              have hbh2 : bh b = bh c' := by simp [bh] at hlr; omega
              rw [hfuel] at hd
              simp only [RBT.Sb_miscolor_join_2._join] at hd
              rw [sb_join_eq_sf_join (fuel - 1) hb hc' hbh2 cb cc' hbc_no] at hd
              cases h2' : RBT.Sf._join b c' (fuel - 1) with
              | none => simp [h2'] at hd
              | some bc =>
                simp only [h2'] at hd
                have hred := sf_join_isRed (fuel - 1) hb hc' hbh2 h2'
                simp only [hasInnerRedBelowBlack, topBlackRight, topBlackLeft] at hbad
                rw [hbad] at hred
                cases bc with
                | E => simp [isRed] at hred
                | T cbc b' z vz c'' =>
                  cases cbc with
                  | B => simp [isRed] at hred
                  | R =>
                    injection hd with h; subst h
                    have hch := sf_join_red_children (fuel - 1) hb hc' hbh2 cb cc' hbc_no h2'
                    simp only [failsAtRoot, Bool.or_eq_true, Bool.and_eq_true] at hmem
                    have hnr : noRedRed
                        (RBT.Sb_miscolor_join_2.blacken
                          (T R (T R a ak av b') z vz (T R c'' ck cv d))) = false := by
                      simp only [RBT.Sb_miscolor_join_2.blacken, noRedRed]
                      rcases hmem with ⟨hout, _⟩ | hip
                      · rcases hout with ha_r | hd_r
                        · cases a with | E => simp [isRed] at ha_r | T ca _ _ _ _ => cases ca <;> simp [isRed, blackRoot] at ha_r ⊢
                        · cases d with | E => simp [isRed] at hd_r | T cd _ _ _ _ => cases cd <;> simp [isRed, blackRoot] at hd_r ⊢
                      · rw [hip] at hch
                        simp only [Bool.or_eq_true] at hch
                        rcases hch with hb'_r | hc''_r
                        · cases b' with | E => simp [isRed] at hb'_r | T cb' _ _ _ _ => cases cb' <;> simp [isRed, blackRoot] at hb'_r ⊢
                        · cases c'' with | E => simp [isRed] at hc''_r | T cc'' _ _ _ _ => cases cc'' <;> simp [isRed, blackRoot] at hc''_r ⊢
                    simp [isRBT, hnr]
            · obtain ⟨_, _, hinc⟩ := sb_join_bad fuel hl hr hlr cl cr hbad hd
              have hcf := hinc hsimp
              simp [isRBT, consistentBlackHeight_blacken_iff, hcf]

/-! ## Claim 2: Fix Correctness (FC) — RESTRICTED (`2 * Sf.size x.t < fuel`), REFUTED without it -/

/-- **Fix correctness (FC)** under the fuel bound `2 * Sf.size x.t < fuel` (from `Lib.Sf`). -/
theorem fix_correctness : ∀ x : Input, Valid x → 2 * RBT.Sf.size x.t < fuel →
    member x = true → Pf x := by
  intro x hvalid hfuel _
  have h := RBT.SpecSf.prop_DeleteValid_valid hvalid hfuel x.k
  simp [Pf, Holds, h]

/-- Full all-black BST of height `n` with keys in `[lo, lo + 2^n - 1)`. -/
def fullBlack (lo : Int) : Nat → Tree
  | 0 => E
  | n + 1 =>
    let half : Int := (2 : Int) ^ n
    T B (fullBlack lo n) (lo + half - 1) 0 (fullBlack (lo + half) n)

private theorem pow2_pos (n : Nat) : (0 : Int) < (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

private theorem fullBlack_keys (lo : Int) (n : Nat) :
    ∀ kv ∈ toList (fullBlack lo n), lo ≤ kv.1 ∧ kv.1 < lo + (2 : Int) ^ n - 1 := by
  induction n generalizing lo with
  | zero => simp [fullBlack, toList]
  | succ n ih =>
    intro kv hkv
    have hp := pow2_pos n
    have hp1 : (2 : Int) ^ (n + 1) = (2 : Int) ^ n + (2 : Int) ^ n := by
      rw [Int.pow_succ]; omega
    simp only [fullBlack, toList, List.append_assoc, List.singleton_append,
      List.mem_append, List.mem_cons] at hkv
    rcases hkv with h | rfl | h
    · have := ih lo kv h; omega
    · omega
    · have := ih (lo + (2 : Int) ^ n) kv h; omega

private theorem isBST_fullBlack (lo : Int) (n : Nat) : isBST (fullBlack lo n) = true := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [fullBlack]
    rw [isBST_T_iff]
    refine ⟨ih lo, ih (lo + (2 : Int) ^ n), fun kv h => (fullBlack_keys lo n kv h).2,
      fun kv h => by have := (fullBlack_keys (lo + (2 : Int) ^ n) n kv h).1; omega⟩

private theorem cbh_fullBlack (lo : Int) (n : Nat) :
    consistentBlackHeight (fullBlack lo n) = true ∧ bh (fullBlack lo n) = n := by
  induction n generalizing lo with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hl, hbl⟩ := ih lo
    obtain ⟨hr, hbr⟩ := ih (lo + (2 : Int) ^ n)
    simp only [fullBlack, consistentBlackHeight_T_iff, bh]
    exact ⟨⟨hl, hr, by omega⟩, by omega⟩

private theorem noRedRed_fullBlack (lo : Int) (n : Nat) : noRedRed (fullBlack lo n) = true := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => simp only [fullBlack, noRedRed_T_B]; exact ⟨ih lo, ih (lo + (2 : Int) ^ n)⟩

private theorem blackRoot_fullBlack (lo : Int) (n : Nat) : blackRoot (fullBlack lo n) = true := by
  cases n <;> rfl

private theorem sf_join_fullBlack_none : ∀ (f n : Nat) (lo1 lo2 : Int),
    f ≤ n → RBT.Sf._join (fullBlack lo1 n) (fullBlack lo2 n) f = none
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, _, h => by omega
  | f' + 1, m + 1, lo1, lo2, h => by
    simp only [fullBlack, RBT.Sf._join]
    rw [sf_join_fullBlack_none f' m (lo1 + (2 : Int) ^ m) lo2 (by omega)]

private theorem sb_join_fullBlack_none : ∀ (f n : Nat) (lo1 lo2 : Int),
    f ≤ n → RBT.Sb_miscolor_join_2._join (fullBlack lo1 n) (fullBlack lo2 n) f = none
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, _, h => by omega
  | f' + 1, m + 1, lo1, lo2, h => by
    simp only [fullBlack, RBT.Sb_miscolor_join_2._join]
    rw [sb_join_fullBlack_none f' m (lo1 + (2 : Int) ^ m) lo2 (by omega)]

/-- Symbolic witness of black height `m + 3`: root deletion enters `_join` on two `fullBlack`
trees of height `m + 1`, exhausting `fuel` when `m + 1 = fuel`. -/
def fuelWitnessOf (m : Nat) : Input :=
  let n := m + 1
  let M : Int := (2 : Int) ^ n
  let a := T R (fullBlack 0 n) (M - 1) 0 (fullBlack M n)
  let b := T R (fullBlack (2 * M) n) (3 * M - 1) 0 (fullBlack (3 * M) n)
  let l := T B a (2 * M - 1) 0 b
  let c := fullBlack (4 * M) n
  let d := fullBlack (5 * M) n
  let r := T B c (5 * M - 1) 0 d
  ⟨T B l (4 * M - 1) 0 r, 4 * M - 1⟩

def fuelWitness : Input := fuelWitnessOf (fuel - 1)

private theorem valid_fuelWitnessOf (m : Nat) : Valid (fuelWitnessOf m) := by
  dsimp only [Valid, fuelWitnessOf]
  have hM : (0 : Int) < (2 : Int) ^ (m + 1) := pow2_pos (m + 1)
  rw [isRBT_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isBST_T_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isBST_T_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [isBST_T_iff]
        refine ⟨isBST_fullBlack 0 (m + 1), isBST_fullBlack ((2 : Int) ^ (m + 1)) (m + 1),
          fun kv h => by have := (fullBlack_keys 0 (m + 1) kv h).2; omega,
          fun kv h => by have := (fullBlack_keys ((2 : Int) ^ (m + 1)) (m + 1) kv h).1; omega⟩
      · rw [isBST_T_iff]
        refine ⟨isBST_fullBlack (2 * (2 : Int) ^ (m + 1)) (m + 1),
          isBST_fullBlack (3 * (2 : Int) ^ (m + 1)) (m + 1),
          fun kv h => by have := (fullBlack_keys (2 * (2 : Int) ^ (m + 1)) (m + 1) kv h).2; omega,
          fun kv h => by have := (fullBlack_keys (3 * (2 : Int) ^ (m + 1)) (m + 1) kv h).1; omega⟩
      · intro kv hkv
        simp only [toList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hkv
        rcases hkv with h | rfl | h
        · have := (fullBlack_keys 0 (m + 1) kv h).2; omega
        · omega
        · have := (fullBlack_keys ((2 : Int) ^ (m + 1)) (m + 1) kv h).2; omega
      · intro kv hkv
        simp only [toList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hkv
        rcases hkv with h | rfl | h
        · have := (fullBlack_keys (2 * (2 : Int) ^ (m + 1)) (m + 1) kv h).1; omega
        · omega
        · have := (fullBlack_keys (3 * (2 : Int) ^ (m + 1)) (m + 1) kv h).1; omega
    · rw [isBST_T_iff]
      refine ⟨isBST_fullBlack (4 * (2 : Int) ^ (m + 1)) (m + 1),
        isBST_fullBlack (5 * (2 : Int) ^ (m + 1)) (m + 1),
        fun kv h => by have := (fullBlack_keys (4 * (2 : Int) ^ (m + 1)) (m + 1) kv h).2; omega,
        fun kv h => by have := (fullBlack_keys (5 * (2 : Int) ^ (m + 1)) (m + 1) kv h).1; omega⟩
    · intro kv hkv
      simp only [toList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hkv
      rcases hkv with h | rfl | h | rfl | h | rfl | h
      · have := (fullBlack_keys 0 (m + 1) kv h).2; omega
      · omega
      · have := (fullBlack_keys ((2 : Int) ^ (m + 1)) (m + 1) kv h).2; omega
      · omega
      · have := (fullBlack_keys (2 * (2 : Int) ^ (m + 1)) (m + 1) kv h).2; omega
      · omega
      · have := (fullBlack_keys (3 * (2 : Int) ^ (m + 1)) (m + 1) kv h).2; omega
    · intro kv hkv
      simp only [toList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hkv
      rcases hkv with h | rfl | h
      · have := (fullBlack_keys (4 * (2 : Int) ^ (m + 1)) (m + 1) kv h).1; omega
      · omega
      · have := (fullBlack_keys (5 * (2 : Int) ^ (m + 1)) (m + 1) kv h).1; omega
  · have h0 := cbh_fullBlack 0 (m + 1)
    have h1 := cbh_fullBlack ((2 : Int) ^ (m + 1)) (m + 1)
    have h2 := cbh_fullBlack (2 * (2 : Int) ^ (m + 1)) (m + 1)
    have h3 := cbh_fullBlack (3 * (2 : Int) ^ (m + 1)) (m + 1)
    have h4 := cbh_fullBlack (4 * (2 : Int) ^ (m + 1)) (m + 1)
    have h5 := cbh_fullBlack (5 * (2 : Int) ^ (m + 1)) (m + 1)
    simp only [consistentBlackHeight_T_iff, bh, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2,
      h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, and_self]
  · simp only [noRedRed_T_B, noRedRed_T_R, blackRoot_fullBlack, noRedRed_fullBlack, and_self]

private theorem member_fuelWitnessOf (m : Nat) : member (fuelWitnessOf m) = true := by
  simp [fuelWitnessOf, member, failsAtRoot, isRed, hasRedNearRightSpine]

private theorem sf_join_fuelWitnessOf_none (m f : Nat) (h2 : 2 ≤ f) (hf : f ≤ m + 1) :
    RBT.Sf._join
      (T B (T R (fullBlack 0 (m + 1)) ((2 : Int) ^ (m + 1) - 1) 0
              (fullBlack ((2 : Int) ^ (m + 1)) (m + 1)))
        (2 * (2 : Int) ^ (m + 1) - 1) 0
        (T R (fullBlack (2 * (2 : Int) ^ (m + 1)) (m + 1)) (3 * (2 : Int) ^ (m + 1) - 1) 0
              (fullBlack (3 * (2 : Int) ^ (m + 1)) (m + 1))))
      (T B (fullBlack (4 * (2 : Int) ^ (m + 1)) (m + 1)) (5 * (2 : Int) ^ (m + 1) - 1) 0
        (fullBlack (5 * (2 : Int) ^ (m + 1)) (m + 1)))
      f = none := by
  cases f with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 =>
      have hstep : RBT.Sf._join
          (T R (fullBlack (2 * (2 : Int) ^ (m + 1)) (m + 1)) (3 * (2 : Int) ^ (m + 1) - 1) 0
                (fullBlack (3 * (2 : Int) ^ (m + 1)) (m + 1)))
          (fullBlack (4 * (2 : Int) ^ (m + 1)) (m + 1)) (f2 + 1) = none := by
        have hnone := sf_join_fullBlack_none f2 (m + 1)
          (3 * (2 : Int) ^ (m + 1)) (4 * (2 : Int) ^ (m + 1)) (by omega)
        simp only [fullBlack] at hnone ⊢
        simp only [RBT.Sf._join, Option.bind_eq_bind, hnone, Option.bind_none]
      rw [RBT.Sf._join, hstep]

private theorem sb_join_fuelWitnessOf_none (m f : Nat) (h2 : 2 ≤ f) (hf : f ≤ m + 1) :
    RBT.Sb_miscolor_join_2._join
      (T B (T R (fullBlack 0 (m + 1)) ((2 : Int) ^ (m + 1) - 1) 0
              (fullBlack ((2 : Int) ^ (m + 1)) (m + 1)))
        (2 * (2 : Int) ^ (m + 1) - 1) 0
        (T R (fullBlack (2 * (2 : Int) ^ (m + 1)) (m + 1)) (3 * (2 : Int) ^ (m + 1) - 1) 0
              (fullBlack (3 * (2 : Int) ^ (m + 1)) (m + 1))))
      (T B (fullBlack (4 * (2 : Int) ^ (m + 1)) (m + 1)) (5 * (2 : Int) ^ (m + 1) - 1) 0
        (fullBlack (5 * (2 : Int) ^ (m + 1)) (m + 1)))
      f = none := by
  cases f with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 =>
      have hstep : RBT.Sb_miscolor_join_2._join
          (T R (fullBlack (2 * (2 : Int) ^ (m + 1)) (m + 1)) (3 * (2 : Int) ^ (m + 1) - 1) 0
                (fullBlack (3 * (2 : Int) ^ (m + 1)) (m + 1)))
          (fullBlack (4 * (2 : Int) ^ (m + 1)) (m + 1)) (f2 + 1) = none := by
        have hnone := sb_join_fullBlack_none f2 (m + 1)
          (3 * (2 : Int) ^ (m + 1)) (4 * (2 : Int) ^ (m + 1)) (by omega)
        simp only [fullBlack] at hnone ⊢
        simp only [RBT.Sb_miscolor_join_2._join, Option.bind_eq_bind, hnone, Option.bind_none]
      rw [RBT.Sb_miscolor_join_2._join, hstep]

private theorem sf_delete_fuelWitness_none :
    RBT.Sf.delete fuelWitness.k fuelWitness.t = none := by
  dsimp only [fuelWitness, fuelWitnessOf]
  rw [sf_delete_root, sf_join_fuelWitnessOf_none (fuel - 1) fuel (by decide) (by decide)]

private theorem sb_delete_fuelWitness_none :
    RBT.Sb_miscolor_join_2.delete fuelWitness.k fuelWitness.t = none := by
  dsimp only [fuelWitness, fuelWitnessOf]
  rw [sb_delete_root, sb_join_fuelWitnessOf_none (fuel - 1) fuel (by decide) (by decide)]

/-- Without a fuel hypothesis, **FC** is REFUTED by `fuelWitness`. -/
theorem fix_correctness_refuted_without_fuel :
    ∃ x : Input, Valid x ∧ member x = true ∧ ¬ Pf x := by
  refine ⟨fuelWitness, valid_fuelWitnessOf (fuel - 1), member_fuelWitnessOf (fuel - 1), ?_⟩
  intro hPf
  apply hPf
  have hv : isRBT fuelWitness.t = true := valid_fuelWitnessOf (fuel - 1)
  simp [RBT.SpecSf.prop_DeleteValid, implies, hv, sf_delete_fuelWitness_none]

/-! ## Claim 3: Fix Soundness (FS) — REFUTED -/

/-- Minimal 4-node witness refuting plain Fix Soundness.
Root key `2` has two black children; `b = T R E 1 0 E` triggers the buggy `_join` arm, but
top-level `blacken` yields a valid RBT `T B (T R E 0 0 E) 1 0 (T R E 3 0 E)`, whereas `Sf`
produces `T B (T B E 0 0 E) 1 0 (T B E 3 0 E)`. -/
def fsWitness : Input :=
  ⟨T B (T B E 0 0 (T R E 1 0 E)) 2 0 (T B E 3 0 E), 2⟩

/-- **Fix soundness (FS)**: REFUTED by the minimal 4-node witness `fsWitness`. -/
theorem fix_soundness_refuted :
    ∃ x : Input, Valid x ∧ member x = false ∧
      RBT.Sb_miscolor_join_2.delete x.k x.t ≠ RBT.Sf.delete x.k x.t :=
  ⟨fsWitness, by unfold Valid; decide, by decide, by decide⟩

/-! ## FS Quantified (1): Projection α — PROVED unconditionally -/

/-- Projection α: in-order bindings and RBT validity of the `Option Tree` output. -/
def alpha : Option Tree → Option (List (Int × Int) × Bool)
  | none => none
  | some t' => some (toList t', isRBT t')

/-- `DeleteValid` expressed as a function of the input tree and `delete`'s output. -/
def P_out (t : Tree) (o : Option Tree) : Prop :=
  Holds (isRBT t -=> match o with | none => false | some t' => isRBT t')

theorem P_iff_P_out (x : Input) : P x ↔ P_out x.t (RBT.Sb_miscolor_join_2.delete x.k x.t) :=
  Iff.rfl

theorem Pf_iff_P_out (x : Input) : Pf x ↔ P_out x.t (RBT.Sf.delete x.k x.t) :=
  Iff.rfl

/-- **Factoring lemma**: `P_out` reads `delete`'s output only through `alpha`. -/
theorem P_out_congr_alpha (t : Tree) {o1 o2 : Option Tree} (h : alpha o1 = alpha o2) :
    P_out t o1 ↔ P_out t o2 := by
  cases o1 <;> cases o2
  · exact Iff.rfl
  · simp [alpha] at h
  · simp [alpha] at h
  · simp only [alpha, Option.some.injEq, Prod.mk.injEq] at h
    simp [P_out, h.2]

/-- Off `failsBelowRoot`, `Sb.del` and `Sf.del` agree for any fuel (no fuel bound, no `Lib.Sf`). -/
private theorem sb_del_eq_sf_del (k : Int) : ∀ (t : Tree) (f : Nat),
    consistentBlackHeight t = true → noRedRed t = true →
    failsBelowRoot k t = false →
    RBT.Sb_miscolor_join_2.del k t f = RBT.Sf.del k t f
  | _, 0, _, _, _ => rfl
  | E, _ + 1, _, _, _ => rfl
  | T c l y vy r, f' + 1, ht, ct, hno => by
    obtain ⟨hl, hr, hlr⟩ := (consistentBlackHeight_T_iff c l y vy r).mp ht
    obtain ⟨cl, cr, _⟩ := (noRedRed_T_iff c l y vy r).mp ct
    simp only [failsBelowRoot] at hno
    simp only [RBT.Sb_miscolor_join_2.del, RBT.Sf.del]
    split at hno
    · next hlt =>
        simp only [hlt, ite_true]
        cases f' with
        | zero => rfl
        | succ f'' =>
          have hrec := sb_del_eq_sf_del k l f'' hl cl hno
          cases l with
          | E => simp [RBT.Sb_miscolor_join_2.delLeft, RBT.Sf.delLeft, hrec]
          | T col1 _ _ _ _ =>
            cases col1 with
            | R => simp [RBT.Sb_miscolor_join_2.delLeft, RBT.Sf.delLeft, hrec]
            | B =>
              simp only [RBT.Sb_miscolor_join_2.delLeft, RBT.Sf.delLeft, Option.bind_eq_bind, hrec]
              cases RBT.Sf.del k (T B _ _ _ _) f'' with
              | none => rfl
              | some t' => exact sb_balLeft_eq ..
    · next hlt =>
      split at hno
      · next hgt =>
          simp only [hlt, hgt, ite_false, ite_true]
          cases f' with
          | zero => rfl
          | succ f'' =>
            have hrec := sb_del_eq_sf_del k r f'' hr cr hno
            cases r with
            | E => simp [RBT.Sb_miscolor_join_2.delRight, RBT.Sf.delRight, hrec]
            | T col2 _ _ _ _ =>
              cases col2 with
              | R => simp [RBT.Sb_miscolor_join_2.delRight, RBT.Sf.delRight, hrec]
              | B =>
                simp only [RBT.Sb_miscolor_join_2.delRight, RBT.Sf.delRight,
                  Option.bind_eq_bind, hrec]
                cases RBT.Sf.del k (T B _ _ _ _) f'' with
                | none => rfl
                | some t' => exact sb_balRight_eq ..
      · next hgt =>
          simp only [hlt, hgt, ite_false, RBT.Sb_miscolor_join_2.join, RBT.Sf.join]
          exact sb_join_eq_sf_join fuel hl hr hlr cl cr hno

/-- The exact collateral region: root black-black deletion where `Sb` miscolors only the top
join and all four resulting grandchildren are black. -/
def isRootCollateral (x : Input) : Prop :=
  ∃ c a ak av b c' ck cv d vy,
    x.t = T c (T B a ak av b) x.k vy (T B c' ck cv d) ∧
    (hasRedNearRightSpine b || hasRedNearLeftSpine c') = true ∧
    hasInnerRedBelowBlack b c' = false ∧
    isRed a = false ∧ isRed d = false ∧ innerPairFails b c' = false

private theorem innerPairFails_of_hasInnerRedBelowBlack {b c : Tree}
    (cb : noRedRed b = true) (cc : noRedRed c = true)
    (h : hasInnerRedBelowBlack b c = true) :
    innerPairFails b c = true := by
  cases b with
  | E => simp [hasInnerRedBelowBlack, topBlackRight] at h
  | T col1 b1 _ _ b2 =>
    cases c with
    | E => cases col1 <;> simp [hasInnerRedBelowBlack, topBlackRight, topBlackLeft] at h
    | T col2 c1 _ _ c2 =>
      cases col1 <;> cases col2
      · simp [innerPairFails, hasRedNearLeftSpine]
      · obtain ⟨_, hbb2, _, _⟩ := (noRedRed_T_R b1 _ _ b2).mp cb
        cases b2 with
        | E => simp [hasInnerRedBelowBlack, topBlackRight, topBlackLeft] at h
        | T cb2 _ _ _ b2r =>
          cases cb2 with
          | R => simp [blackRoot] at hbb2
          | B =>
            simp only [hasInnerRedBelowBlack, topBlackRight, topBlackLeft] at h
            simp only [innerPairFails, hasRedNearRightSpine, hasRedNearLeftSpine]; grind
      · obtain ⟨hbc1, _, _, _⟩ := (noRedRed_T_R c1 _ _ c2).mp cc
        cases c1 with
        | E => simp [hasInnerRedBelowBlack, topBlackRight, topBlackLeft] at h
        | T cc1 c1l _ _ _ =>
          cases cc1 with
          | R => simp [blackRoot] at hbc1
          | B =>
            simp only [hasInnerRedBelowBlack, topBlackRight, topBlackLeft] at h
            simp only [innerPairFails, hasRedNearRightSpine, hasRedNearLeftSpine]; grind
      · simpa [hasInnerRedBelowBlack, topBlackRight, topBlackLeft, innerPairFails] using h

private theorem root_collateral_of_not_member {x : Input} (hv : Valid x)
    (hmem : member x = false) (hfbr : failsBelowRoot x.k x.t = true) :
    isRootCollateral x := by
  obtain ⟨_, ht, ct⟩ := (isRBT_iff x.t).mp hv
  cases hx : x.t with
  | E => simp [failsBelowRoot, hx] at hfbr
  | T c l y vy r =>
    rw [hx] at ht ct
    simp only [member, hx] at hmem
    simp only [failsBelowRoot, hx] at hfbr
    by_cases hlt : x.k < y
    · simp [hlt] at hmem hfbr; rw [hfbr] at hmem; cases hmem
    · by_cases hgt : y < x.k
      · simp [hlt, hgt] at hmem hfbr; rw [hfbr] at hmem; cases hmem
      · have hky : x.k = y := by omega
        subst hky
        simp only [Int.lt_irrefl, ite_false] at hmem hfbr
        cases l with
        | E => simp [failsAtRoot] at hmem; rw [hfbr] at hmem; cases hmem
        | T cl a ak av b =>
          cases cl with
          | R => simp [failsAtRoot] at hmem; rw [hfbr] at hmem; cases hmem
          | B =>
            cases r with
            | E => simp [failsAtRoot] at hmem; rw [hfbr] at hmem; cases hmem
            | T cr c' ck cv d =>
              cases cr with
              | R => simp [failsAtRoot] at hmem; rw [hfbr] at hmem; cases hmem
              | B =>
                simp only [hasInnerRedBelowBlack, topBlackRight, topBlackLeft] at hfbr
                simp only [failsAtRoot, hfbr, Bool.and_true, Bool.or_eq_false_iff] at hmem
                obtain ⟨⟨ha_nr, hd_nr⟩, hip_f⟩ := hmem
                obtain ⟨cl', cr', _⟩ := (noRedRed_T_iff c _ x.k vy _).mp ct
                obtain ⟨_, cb⟩ := (noRedRed_T_B a ak av b).mp cl'
                obtain ⟨cc', _⟩ := (noRedRed_T_B c' ck cv d).mp cr'
                have hno_inner : hasInnerRedBelowBlack b c' = false := by
                  cases hi : hasInnerRedBelowBlack b c' with
                  | false => rfl
                  | true =>
                    have := innerPairFails_of_hasInnerRedBelowBlack cb cc' hi
                    rw [this] at hip_f; cases hip_f
                exact ⟨c, a, ak, av, b, c', ck, cv, d, vy, hx, hfbr, hno_inner, ha_nr, hd_nr, hip_f⟩

/-- **FS quantified (projection α)**: PROVED unconditionally (no fuel bound, no `Lib.Sf`). -/
theorem fix_soundness_alpha : ∀ x : Input, Valid x → member x = false →
    alpha (RBT.Sb_miscolor_join_2.delete x.k x.t) = alpha (RBT.Sf.delete x.k x.t) := by
  intro x hv hmem
  obtain ⟨_, ht, ct⟩ := (isRBT_iff x.t).mp hv
  cases hfbr : failsBelowRoot x.k x.t with
  | false =>
    have hdel := sb_del_eq_sf_del x.k x.t fuel ht ct hfbr
    have hEq : RBT.Sb_miscolor_join_2.delete x.k x.t = RBT.Sf.delete x.k x.t := by
      simp only [RBT.Sb_miscolor_join_2.delete, RBT.Sf.delete, Option.bind_eq_bind, hdel]
      cases RBT.Sf.del x.k x.t fuel with
      | none => rfl
      | some t0 => simp [sb_blacken_eq]
    rw [hEq]
  | true =>
    obtain ⟨c, a, ak, av, b, c', ck, cv, d, vy, hxt, hir, hno_inner, ha_nr, hd_nr, hip_f⟩ :=
      root_collateral_of_not_member hv hmem hfbr
    rw [hxt] at ht ct
    obtain ⟨hl, hr, hlr⟩ := (consistentBlackHeight_T_iff c _ x.k vy _).mp ht
    obtain ⟨cl', cr', _⟩ := (noRedRed_T_iff c _ x.k vy _).mp ct
    obtain ⟨_, hb, _⟩ := (consistentBlackHeight_T_iff B a ak av b).mp hl
    obtain ⟨hc', _, _⟩ := (consistentBlackHeight_T_iff B c' ck cv d).mp hr
    obtain ⟨_, cb⟩ := (noRedRed_T_B a ak av b).mp cl'
    obtain ⟨cc', _⟩ := (noRedRed_T_B c' ck cv d).mp cr'
    have hbh2 : bh b = bh c' := by simp [bh] at hlr; omega
    have hfuel : fuel = (fuel - 1) + 1 := rfl
    have hjeq := sb_join_eq_sf_join (fuel - 1) hb hc' hbh2 cb cc' hno_inner
    rw [hxt, sb_delete_root, sf_delete_root, hfuel]
    simp only [RBT.Sb_miscolor_join_2._join, RBT.Sf._join, hjeq]
    cases h2' : RBT.Sf._join b c' (fuel - 1) with
    | none => rfl
    | some bc =>
      have hred := sf_join_isRed (fuel - 1) hb hc' hbh2 h2'
      rw [hir] at hred
      cases bc with
      | E => simp [isRed] at hred
      | T cbc b' z vz c'' =>
        cases cbc with
        | B => simp [isRed] at hred
        | R =>
          have hch := sf_join_red_children (fuel - 1) hb hc' hbh2 cb cc' hno_inner h2'
          rw [hip_f, Bool.or_eq_false_iff] at hch
          have hba := blackRoot_eq_true_of_isRed_false ha_nr
          have hbb' := blackRoot_eq_true_of_isRed_false hch.1
          have hbc'' := blackRoot_eq_true_of_isRed_false hch.2
          have hbd := blackRoot_eq_true_of_isRed_false hd_nr
          simp only [RBT.Sb_miscolor_join_2.blacken, RBT.Sf.blacken,
            alpha, Option.some.injEq, Prod.mk.injEq]
          refine ⟨rfl, ?_⟩
          have hbst : isBST (T B (T R a ak av b') z vz (T R c'' ck cv d)) =
              isBST (T B (T B a ak av b') z vz (T B c'' ck cv d)) :=
            Bool.eq_iff_iff.mpr (isBST_of_toList_eq rfl)
          have hcbh : consistentBlackHeight (T B (T R a ak av b') z vz (T R c'' ck cv d)) =
              consistentBlackHeight (T B (T B a ak av b') z vz (T B c'' ck cv d)) := by
            apply Bool.eq_iff_iff.mpr
            simp only [consistentBlackHeight_T_iff, bh]; grind
          have hnrr : noRedRed (T B (T R a ak av b') z vz (T R c'' ck cv d)) =
              noRedRed (T B (T B a ak av b') z vz (T B c'' ck cv d)) := by
            simp [noRedRed, hba, hbb', hbc'', hbd]
          simp only [isRBT, hbst, hcbh, hnrr]

/-- Corollary of projection α + factoring lemma: on valid non-members, `P` and `Pf` agree
unconditionally (no fuel bound, no `Lib.Sf`). -/
theorem fix_soundness_P : ∀ x : Input, Valid x → member x = false → (P x ↔ Pf x) := by
  intro x hv hmem
  rw [P_iff_P_out, Pf_iff_P_out]
  exact P_out_congr_alpha x.t (fix_soundness_alpha x hv hmem)

/-! ## FS Quantified (2): Exact Footprint `r` (pure input condition) -/

/-- Pure input condition for the exact footprint: `x.k` does not occur at a node whose children
satisfy `hasInnerRedBelowBlack`. -/
def r_fp (x : Input) : Prop := failsBelowRoot x.k x.t = false

/-- **Footprint sound direction**: PROVED unconditionally (no fuel bound, no `Lib.Sf`). -/
theorem footprint_sound : ∀ x : Input, Valid x → r_fp x →
    RBT.Sb_miscolor_join_2.delete x.k x.t = RBT.Sf.delete x.k x.t := by
  intro x hv hr
  obtain ⟨_, ht, ct⟩ := (isRBT_iff x.t).mp hv
  have hdel := sb_del_eq_sf_del x.k x.t fuel ht ct hr
  simp only [RBT.Sb_miscolor_join_2.delete, RBT.Sf.delete, Option.bind_eq_bind, hdel]
  cases RBT.Sf.del x.k x.t fuel with
  | none => rfl
  | some t0 => simp [sb_blacken_eq]

/-- **Footprint exact direction**: RESTRICTED to `2 * Sf.size x.t < fuel` (uses `Lib.Sf`). -/
theorem footprint_exact : ∀ x : Input, Valid x → 2 * RBT.Sf.size x.t < fuel → ¬ r_fp x →
    RBT.Sb_miscolor_join_2.delete x.k x.t ≠ RBT.Sf.delete x.k x.t := by
  intro x hv hfuel hnr heq
  have hfbr : failsBelowRoot x.k x.t = true := by
    cases h : failsBelowRoot x.k x.t with
    | true => rfl
    | false => exact absurd h hnr
  cases hmem : member x with
  | true =>
    have hnotP := bug_soundness x hv hmem
    have hPf := fix_correctness x hv hfuel hmem
    apply hnotP
    rw [P_iff_P_out, heq, ← Pf_iff_P_out]
    exact hPf
  | false =>
    obtain ⟨c, a, ak, av, b, c', ck, cv, d, vy, hxt, hir, hno_inner, _, _, _⟩ :=
      root_collateral_of_not_member hv hmem hfbr
    obtain ⟨t', hsf, _, _, _⟩ := RBT.Sf.delete_correct x.k hv hfuel
    obtain ⟨_, ht, ct⟩ := (isRBT_iff x.t).mp hv
    rw [hxt] at ht ct hsf heq
    obtain ⟨hl, hr, hlr⟩ := (consistentBlackHeight_T_iff c _ x.k vy _).mp ht
    obtain ⟨cl', cr', _⟩ := (noRedRed_T_iff c _ x.k vy _).mp ct
    obtain ⟨_, hb, _⟩ := (consistentBlackHeight_T_iff B a ak av b).mp hl
    obtain ⟨hc', _, _⟩ := (consistentBlackHeight_T_iff B c' ck cv d).mp hr
    obtain ⟨_, cb⟩ := (noRedRed_T_B a ak av b).mp cl'
    obtain ⟨cc', _⟩ := (noRedRed_T_B c' ck cv d).mp cr'
    have hbh2 : bh b = bh c' := by simp [bh] at hlr; omega
    have hfuel' : fuel = (fuel - 1) + 1 := rfl
    have hjeq := sb_join_eq_sf_join (fuel - 1) hb hc' hbh2 cb cc' hno_inner
    rw [sf_delete_root, hfuel'] at hsf
    rw [sb_delete_root, sf_delete_root, hfuel'] at heq
    simp only [RBT.Sb_miscolor_join_2._join, RBT.Sf._join, hjeq] at hsf heq
    cases h2' : RBT.Sf._join b c' (fuel - 1) with
    | none => simp [h2'] at hsf
    | some bc =>
      simp only [h2'] at heq
      have hred := sf_join_isRed (fuel - 1) hb hc' hbh2 h2'
      rw [hir] at hred
      cases bc with
      | E => simp [isRed] at hred
      | T cbc b' z vz c'' =>
        cases cbc with
        | B => simp [isRed] at hred
        | R =>
          simp only [RBT.Sb_miscolor_join_2.blacken, RBT.Sf.blacken] at heq
          cases heq

/-- Without a fuel hypothesis, `footprint_exact` is REFUTED by `fuelWitness` (both return `none`). -/
theorem footprint_exact_refuted_without_fuel :
    ∃ x : Input, Valid x ∧ ¬ r_fp x ∧
      RBT.Sb_miscolor_join_2.delete x.k x.t = RBT.Sf.delete x.k x.t := by
  refine ⟨fuelWitness, valid_fuelWitnessOf (fuel - 1), ?_, ?_⟩
  · intro hr
    unfold r_fp at hr
    have : failsBelowRoot fuelWitness.k fuelWitness.t = true := by
      simp [fuelWitness, fuelWitnessOf, failsBelowRoot, hasInnerRedBelowBlack,
        topBlackRight, topBlackLeft, hasRedNearRightSpine]
    rw [this] at hr; cases hr
  · rw [sb_delete_fuelWitness_none, sf_delete_fuelWitness_none]

/-- `b ⊆ ¬r`: every member lies inside the footprint's complement `¬r_fp`. -/
theorem not_r_of_member : ∀ x : Input, member x = true → ¬ r_fp x := by
  intro x hmem hr
  cases hx : x.t with
  | E => simp [member, hx] at hmem
  | T c l y vy r =>
    simp only [member, hx] at hmem
    simp only [r_fp, failsBelowRoot, hx] at hr
    by_cases hlt : x.k < y
    · simp [hlt] at hmem hr; rw [hmem] at hr; cases hr
    · by_cases hgt : y < x.k
      · simp [hlt, hgt] at hmem hr; rw [hmem] at hr; cases hr
      · simp only [hlt, hgt, ite_false] at hmem hr
        have hbad := failsAtRoot_imp_hasInnerRedBelowBlack hmem
        rw [hbad] at hr; cases hr

/-- `¬r ⊄ b`: witnessed by `fsWitness`. -/
theorem not_r_not_member : ∃ x : Input, Valid x ∧ ¬ r_fp x ∧ member x = false :=
  ⟨fsWitness, by unfold Valid; decide, by unfold r_fp; decide, by decide⟩

/-- Exact characterization of `¬r ∖ b`: on valid inputs, `¬r_fp x ∧ member x = false` holds iff
`isRootCollateral x` (root black-black deletion with no deeper hit and no red grandchildren).
Every input in `¬r ∖ b` is a color-only collateral change preserving `alpha` and `P`. -/
theorem collateral_iff (x : Input) (hv : Valid x) :
    (¬ r_fp x ∧ member x = false) ↔ isRootCollateral x := by
  constructor
  · rintro ⟨hnr, hmem⟩
    have hfbr : failsBelowRoot x.k x.t = true := by
      cases h : failsBelowRoot x.k x.t with
      | true => rfl
      | false => exact absurd h hnr
    exact root_collateral_of_not_member hv hmem hfbr
  · rintro ⟨c, a, ak, av, b, c', ck, cv, d, vy, hxt, hir, _, ha_nr, hd_nr, hip_f⟩
    constructor
    · intro hr
      simp only [r_fp, hxt, failsBelowRoot, Int.lt_irrefl, ite_false,
        hasInnerRedBelowBlack, topBlackRight, topBlackLeft, hir] at hr
      cases hr
    · simp [member, hxt, Int.lt_irrefl, failsAtRoot, ha_nr, hd_nr, hip_f]

end RBT.Claims.miscolor_join_2
