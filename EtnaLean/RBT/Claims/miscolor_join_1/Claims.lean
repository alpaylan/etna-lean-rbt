import EtnaLean.RBT.Claims.miscolor_join_1.Pred
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/miscolor_join_1: bug soundness, fix correctness, fix soundness, and quantification

Mutant `miscolor_join_1` alters the `(T R, T R)` arm of `_join`: when the recursive `_join b c`
returns a red-rooted tree `some (T R b' z vz c')`, `Sb._join` colors the two children black
(`T R (T B a x vx b') z vz (T B c' y vy d)`) instead of red.

Main results:
- **Bug soundness (BS)** (`bug_soundness`): PROVED unconditionally (no fuel bound needed, because
  fuel exhaustion returns `none`, which also fails `DeleteValid`). Uses no `Lib/Sf` theorems.
- **Fix correctness (FC)** (`fix_correctness`): RESTRICTED to `2 * Sf.size x.t < fuel`;
  REFUTED without the fuel bound (`fix_correctness_refuted_without_fuel`, symbolic 50000-level
  left chain `fcWitness`).
- **Fix soundness (FS)** (`fix_soundness_refuted`): REFUTED by a minimal 8-node concrete witness
  `fsWitness` checked by `decide`.
- **FS quantified — exact footprint** (`r_fp x := checkAtKey false x.k x.t = false`, a pure input
  condition):
  - `footprint_sound`: PROVED unconditionally (`Valid x → r_fp x → Sb x = Sf x`), uses no `Lib/Sf`.
  - `footprint_exact`: PROVED under `2 * Sf.size x.t < fuel`, REFUTED without it (`fcWitness`).
  - `footprint_iff`: `Valid x → 2 * Sf.size x.t < fuel → (Sb x = Sf x ↔ r_fp x)`.
  - `b ⊆ ¬r_fp` (`not_r_fp_of_member`), `¬r_fp ⊄ b` (`not_r_fp_not_member`), and every element of
    `¬r_fp \ b` is a root-only collateral change (`collateral_char`).
- **FS quantified — projection `α`** (`alpha o := o.map (fun t' => (toList t', isRBT t'))`):
  - `fix_soundness_alpha`: PROVED unconditionally (`Valid x → member x = false → α (Sb x) = α (Sf x)`),
    uses no `Lib/Sf`.
  - Factoring lemma (`deleteValidOut_congr_alpha`, `P_iff_Pf_of_alpha`) and corollary
    `fix_soundness_P : Valid x → member x = false → (P x ↔ Pf x)`.
-/

namespace RBT.Claims.miscolor_join_1
open RBT Color Tree RBT.SpecLib Etna

abbrev Sb := RBT.Sb_miscolor_join_1.delete
abbrev Sf := RBT.Sf.delete

/-! ## Section 1: Shared helpers (Sb/Sf congruence, spine red-pair unfolding, `isRed` of `_join`) -/

private theorem sb_blacken_eq (t : Tree) :
    RBT.Sb_miscolor_join_1.blacken t = RBT.Sf.blacken t := by
  cases t <;> rfl

private theorem sb_redden_eq (t : Tree) :
    RBT.Sb_miscolor_join_1.redden t = RBT.Sf.redden t := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> rfl

private theorem sb_balance_eq (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    RBT.Sb_miscolor_join_1.balance c l k v r = RBT.Sf.balance c l k v r := by
  unfold RBT.Sb_miscolor_join_1.balance RBT.Sf.balance
  split <;> simp_all

private theorem sb_balLeft_eq (l : Tree) (k v : Int) (r : Tree) :
    RBT.Sb_miscolor_join_1.balLeft l k v r = RBT.Sf.balLeft l k v r := by
  unfold RBT.Sb_miscolor_join_1.balLeft RBT.Sf.balLeft
  split <;> simp_all [sb_balance_eq, sb_redden_eq]

private theorem sb_balRight_eq (l : Tree) (k v : Int) (r : Tree) :
    RBT.Sb_miscolor_join_1.balRight l k v r = RBT.Sf.balRight l k v r := by
  unfold RBT.Sb_miscolor_join_1.balRight RBT.Sf.balRight
  split <;> simp_all [sb_balance_eq, sb_redden_eq]

private theorem consistentBlackHeight_blacken_iff (t : Tree) :
    consistentBlackHeight (RBT.Sb_miscolor_join_1.blacken t) = consistentBlackHeight t := by
  cases t with
  | E => rfl
  | T c l k v r =>
    apply Bool.eq_iff_iff.mpr
    simp only [RBT.Sb_miscolor_join_1.blacken, consistentBlackHeight_T_iff]

/-- Every entry in `rightSpineReds t` has black height at most `bh t + 1`, and strictly less
when `t` has a black root. -/
private theorem rightSpineReds_bound {t : Tree} (ht : consistentBlackHeight t = true) :
    (∀ p ∈ rightSpineReds t, p.1 ≤ (bh t : Int) + 1) ∧
    (blackRoot t = true → ∀ p ∈ rightSpineReds t, p.1 < (bh t : Int) + 1) := by
  induction t with
  | E => simp [rightSpineReds]
  | T c l k v r _ ihr =>
    obtain ⟨_, hr, hbh⟩ := (consistentBlackHeight_T_iff c l k v r).mp ht
    obtain ⟨ih1, _⟩ := ihr hr
    cases c with
    | R =>
      refine ⟨?_, fun h => by simp [blackRoot] at h⟩
      intro p hp
      simp only [rightSpineReds, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp [blackHeightGo_snd, bh, hbh]
      · have := ih1 p hp
        simp only [bh]; omega
    | B =>
      have hsub : ∀ p ∈ rightSpineReds r, p.1 < (bh (T B l k v r) : Int) + 1 := by
        intro p hp
        have := ih1 p hp
        simp only [bh]; omega
      exact ⟨fun p hp => by have := hsub p hp; omega, fun _ => hsub⟩

/-- Every entry in `leftSpineReds t` has black height at most `bh t + 1`, and strictly less
when `t` has a black root. -/
private theorem leftSpineReds_bound {t : Tree} (ht : consistentBlackHeight t = true) :
    (∀ p ∈ leftSpineReds t, p.1 ≤ (bh t : Int) + 1) ∧
    (blackRoot t = true → ∀ p ∈ leftSpineReds t, p.1 < (bh t : Int) + 1) := by
  induction t with
  | E => simp [leftSpineReds]
  | T c l k v r ihl _ =>
    obtain ⟨hl, _, _⟩ := (consistentBlackHeight_T_iff c l k v r).mp ht
    obtain ⟨ih1, _⟩ := ihl hl
    cases c with
    | R =>
      refine ⟨?_, fun h => by simp [blackRoot] at h⟩
      intro p hp
      simp only [leftSpineReds, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp [blackHeightGo_snd, bh]
      · have := ih1 p hp
        simp only [bh]; omega
    | B =>
      have hsub : ∀ p ∈ leftSpineReds l, p.1 < (bh (T B l k v r) : Int) + 1 := by
        intro p hp
        have := ih1 p hp
        simp only [bh]; omega
      exact ⟨fun p hp => by have := hsub p hp; omega, fun _ => hsub⟩

private theorem hasFacingRedPair_E_left (s : Bool) (r : Tree) :
    hasFacingRedPair s E r = false := rfl

private theorem hasFacingRedPair_E_right (s : Bool) (l : Tree) :
    hasFacingRedPair s l E = false := by
  simp [hasFacingRedPair, leftSpineReds]

/-- General list-level characterization of `hasFacingRedPair`. -/
private theorem hasFacingRedPair_eq_true_iff (s : Bool) (l r : Tree) :
    hasFacingRedPair s l r = true ↔
      ∃ p ∈ rightSpineReds l, ∃ q ∈ leftSpineReds r,
        p.1 = q.1 ∧ (p.2 = true ∨ q.2 = true) ∧ (s = false ∨ p.1 < (blackHeightGo l).2) := by
  simp only [hasFacingRedPair, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, q, hq, ⟨h1, h2⟩, h3⟩
    exact ⟨p, hp, q, hq, h1, h2, h3⟩
  · rintro ⟨p, hp, q, hq, h1, h2, h3⟩
    exact ⟨p, hp, q, hq, ⟨h1, h2⟩, h3⟩

/-- Unfolding `hasFacingRedPair` on `(R, R)`. -/
private theorem hasFacingRedPair_RR {a1 a2 b1 b2 : Tree} {ak av bk bv : Int}
    (ha : consistentBlackHeight (T R a1 ak av a2) = true)
    (hb : consistentBlackHeight (T R b1 bk bv b2) = true)
    (hab : bh (T R a1 ak av a2) = bh (T R b1 bk bv b2))
    (ca : noRedRed (T R a1 ak av a2) = true)
    (cb : noRedRed (T R b1 bk bv b2) = true) :
    hasFacingRedPair true (T R a1 ak av a2) (T R b1 bk bv b2) =
      hasFacingRedPair false a2 b1 ∧
    hasFacingRedPair false (T R a1 ak av a2) (T R b1 bk bv b2) =
      ((hasRedTouchingRightSpine a2 || hasRedTouchingLeftSpine b1) ||
        hasFacingRedPair false a2 b1) := by
  obtain ⟨_, ha2, hba⟩ := (consistentBlackHeight_T_iff R a1 ak av a2).mp ha
  obtain ⟨hb1, _, _⟩ := (consistentBlackHeight_T_iff R b1 bk bv b2).mp hb
  obtain ⟨_, hba2, _, _⟩ := (noRedRed_T_R a1 ak av a2).mp ca
  obtain ⟨hbb1, _, _, _⟩ := (noRedRed_T_R b1 bk bv b2).mp cb
  have ha2_lt := (rightSpineReds_bound ha2).2 hba2
  have hb1_lt := (leftSpineReds_bound hb1).2 hbb1
  have hbh : bh a2 = bh b1 := by simp [bh] at hab; omega
  have htop : (blackHeightGo (T R a1 ak av a2)).2 = (bh a2 : Int) + 1 := by
    rw [blackHeightGo_snd]; simp [bh]; omega
  have ha2_snd : (blackHeightGo a2).2 = (bh a2 : Int) + 1 := blackHeightGo_snd a2
  have hb1_snd : (blackHeightGo b1).2 = (bh a2 : Int) + 1 := by rw [blackHeightGo_snd, hbh]
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [hasFacingRedPair_eq_true_iff, hasFacingRedPair_eq_true_iff]
    simp only [rightSpineReds, leftSpineReds, List.mem_cons, htop, ha2_snd, hb1_snd,
      Bool.true_eq_false, false_or, true_or, and_true]
    constructor
    · rintro ⟨p, rfl | hp, q, rfl | hq, heq, hor, hlt⟩
      · omega
      · omega
      · have := ha2_lt p hp; omega
      · exact ⟨p, hp, q, hq, heq, hor⟩
    · rintro ⟨p, hp, q, hq, heq, hor⟩
      exact ⟨p, Or.inr hp, q, Or.inr hq, heq, hor, ha2_lt p hp⟩
  · apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true, Bool.or_eq_true,
      hasFacingRedPair_eq_true_iff, hasFacingRedPair_eq_true_iff]
    simp only [rightSpineReds, leftSpineReds, List.mem_cons, ha2_snd, hb1_snd,
      true_or, and_true]
    constructor
    · rintro ⟨p, rfl | hp, q, rfl | hq, heq, hor⟩
      · exact Or.inl hor
      · have := hb1_lt q hq; omega
      · have := ha2_lt p hp; omega
      · exact Or.inr ⟨p, hp, q, hq, heq, hor⟩
    · rintro (hor | ⟨p, hp, q, hq, heq, hor⟩)
      · exact ⟨(_, _), Or.inl rfl, (_, _), Or.inl rfl, rfl, hor⟩
      · exact ⟨p, Or.inr hp, q, Or.inr hq, heq, hor⟩

/-- Unfolding `hasFacingRedPair` on `(R, B)`. -/
private theorem hasFacingRedPair_RB {a1 a2 b1 b2 : Tree} {ak av bk bv : Int}
    (ha : consistentBlackHeight (T R a1 ak av a2) = true)
    (hb : consistentBlackHeight (T B b1 bk bv b2) = true)
    (hab : bh (T R a1 ak av a2) = bh (T B b1 bk bv b2))
    (ca : noRedRed (T R a1 ak av a2) = true) (s : Bool) :
    hasFacingRedPair s (T R a1 ak av a2) (T B b1 bk bv b2) =
      hasFacingRedPair false a2 (T B b1 bk bv b2) := by
  obtain ⟨_, ha2, hba⟩ := (consistentBlackHeight_T_iff R a1 ak av a2).mp ha
  obtain ⟨_, hba2, _, _⟩ := (noRedRed_T_R a1 ak av a2).mp ca
  have ha2_lt := (rightSpineReds_bound ha2).2 hba2
  have hb_lt := (leftSpineReds_bound hb).2 rfl
  have hbh : bh a2 = bh (T B b1 bk bv b2) := by simp [bh] at hab ⊢; omega
  have htop : (blackHeightGo (T R a1 ak av a2)).2 = (bh a2 : Int) + 1 := by
    rw [blackHeightGo_snd]; simp [bh]; omega
  have ha2_snd : (blackHeightGo a2).2 = (bh a2 : Int) + 1 := blackHeightGo_snd a2
  apply Bool.eq_iff_iff.mpr
  rw [hasFacingRedPair_eq_true_iff, hasFacingRedPair_eq_true_iff]
  simp only [rightSpineReds, List.mem_cons, htop, ha2_snd, true_or, and_true]
  constructor
  · rintro ⟨p, rfl | hp, q, hq, heq, hor, _⟩
    · have := hb_lt q hq; omega
    · exact ⟨p, hp, q, hq, heq, hor⟩
  · rintro ⟨p, hp, q, hq, heq, hor⟩
    exact ⟨p, Or.inr hp, q, hq, heq, hor, Or.inr (ha2_lt p hp)⟩

/-- Unfolding `hasFacingRedPair` on `(B, R)`. -/
private theorem hasFacingRedPair_BR {a1 a2 b1 b2 : Tree} {ak av bk bv : Int}
    (ha : consistentBlackHeight (T B a1 ak av a2) = true)
    (hab : bh (T B a1 ak av a2) = bh (T R b1 bk bv b2)) (s : Bool) :
    hasFacingRedPair s (T B a1 ak av a2) (T R b1 bk bv b2) =
      hasFacingRedPair false (T B a1 ak av a2) b1 := by
  have ha_lt := (rightSpineReds_bound ha).2 rfl
  have hbh : bh (T B a1 ak av a2) = bh b1 := by simp [bh] at hab ⊢; omega
  have htop : (blackHeightGo (T B a1 ak av a2)).2 = (bh (T B a1 ak av a2) : Int) + 1 :=
    blackHeightGo_snd _
  have hb1_snd : (blackHeightGo b1).2 = (bh (T B a1 ak av a2) : Int) + 1 := by
    rw [blackHeightGo_snd, hbh]
  apply Bool.eq_iff_iff.mpr
  rw [hasFacingRedPair_eq_true_iff, hasFacingRedPair_eq_true_iff]
  simp only [leftSpineReds, List.mem_cons, htop, hb1_snd, true_or, and_true]
  constructor
  · rintro ⟨p, hp, q, rfl | hq, heq, hor, _⟩
    · have := ha_lt p hp; omega
    · exact ⟨p, hp, q, hq, heq, hor⟩
  · rintro ⟨p, hp, q, hq, heq, hor⟩
    exact ⟨p, hp, q, Or.inr hq, heq, hor, Or.inr (ha_lt p hp)⟩

/-- Unfolding `hasFacingRedPair` on `(B, B)`. -/
private theorem hasFacingRedPair_BB {a1 a2 b1 b2 : Tree} {ak av bk bv : Int}
    (ha : consistentBlackHeight (T B a1 ak av a2) = true) (s : Bool) :
    hasFacingRedPair s (T B a1 ak av a2) (T B b1 bk bv b2) =
      hasFacingRedPair false a2 b1 := by
  have ha_lt := (rightSpineReds_bound ha).2 rfl
  have htop : (blackHeightGo (T B a1 ak av a2)).2 = (bh (T B a1 ak av a2) : Int) + 1 :=
    blackHeightGo_snd _
  apply Bool.eq_iff_iff.mpr
  rw [hasFacingRedPair_eq_true_iff, hasFacingRedPair_eq_true_iff]
  simp only [rightSpineReds, leftSpineReds, htop, true_or, and_true]
  constructor
  · rintro ⟨p, hp, q, hq, heq, hor, _⟩
    exact ⟨p, hp, q, hq, heq, hor⟩
  · rintro ⟨p, hp, q, hq, heq, hor⟩
    exact ⟨p, hp, q, hq, heq, hor, Or.inr (ha_lt p hp)⟩

/-- Root color of `balLeft l k v (T B bc bk bv b2)` when `bc` is not red-rooted. -/
private theorem isRed_balLeft_TB {l bc b2 o : Tree} {k v bk bv : Int}
    (hbc : isRed bc = false)
    (h : RBT.Sf.balLeft l k v (T B bc bk bv b2) = some o) :
    isRed o = (isRed l || isRed b2) := by
  cases l with
  | T cl l1 lk lv l2 =>
    cases cl with
    | R => simp only [RBT.Sf.balLeft, Option.some.injEq] at h; subst h; rfl
    | B =>
      simp only [RBT.Sf.balLeft, Option.some.injEq] at h; subst h
      unfold RBT.Sf.balance
      split <;> simp_all [isRed]
  | E =>
    simp only [RBT.Sf.balLeft, Option.some.injEq] at h; subst h
    unfold RBT.Sf.balance
    split <;> simp_all [isRed]

/-- For consistent equal-black-height trees, `Sf._join` returns a red-rooted tree iff at least one
facing spine has a touching red node. -/
private theorem isRed_sf_join (f : Nat) :
    ∀ {a b j : Tree},
      consistentBlackHeight a = true → consistentBlackHeight b = true → bh a = bh b →
      RBT.Sf._join a b f = some j →
      isRed j = (hasRedTouchingRightSpine a || hasRedTouchingLeftSpine b) := by
  induction f with
  | zero => intro a b j _ _ _ h; simp [RBT.Sf._join] at h
  | succ f ih =>
    intro a b j ha hb hab h
    cases a with
    | E =>
      simp only [RBT.Sf._join, Option.some.injEq] at h; subst h
      cases b with
      | E => rfl
      | T cb b1 bk bv b2 =>
        cases cb with
        | R => rfl
        | B => simp [bh] at hab
    | T ca a1 ak av a2 =>
      cases b with
      | E =>
        cases ca with
        | R => simp only [RBT.Sf._join, Option.some.injEq] at h; subst h; rfl
        | B => simp [bh] at hab
      | T cb b1 bk bv b2 =>
        cases ca <;> cases cb
        · -- R, R
          simp only [RBT.Sf._join] at h
          cases hj : RBT.Sf._join a2 b1 f with
          | none => simp [hj] at h
          | some bc =>
            simp only [hj] at h
            cases bc with
            | E => simp only [Option.some.injEq] at h; subst h; rfl
            | T cbc _ _ _ _ => cases cbc <;> (simp only [Option.some.injEq] at h; subst h; rfl)
        · -- R, B
          simp only [RBT.Sf._join] at h
          cases hj : RBT.Sf._join a2 (T B b1 bk bv b2) f with
          | none => simp [hj] at h
          | some t' => simp only [hj, Bind.bind, Option.bind, Option.some.injEq] at h; subst h; rfl
        · -- B, R
          simp only [RBT.Sf._join] at h
          cases hj : RBT.Sf._join (T B a1 ak av a2) b1 f with
          | none => simp [hj] at h
          | some t' =>
            simp only [hj, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
            simp [isRed, hasRedTouchingLeftSpine]
        · -- B, B
          obtain ⟨_, ha2, _⟩ := (consistentBlackHeight_T_iff B a1 ak av a2).mp ha
          obtain ⟨hb1, _, _⟩ := (consistentBlackHeight_T_iff B b1 bk bv b2).mp hb
          have hbh : bh a2 = bh b1 := by simp [bh] at hab; omega
          simp only [RBT.Sf._join] at h
          cases hj : RBT.Sf._join a2 b1 f with
          | none => simp [hj] at h
          | some bc =>
            have hbc := ih ha2 hb1 hbh hj
            simp only [hj] at h
            cases bc with
            | E =>
              have hred := isRed_balLeft_TB (by rfl) h
              simp only [isRed] at hbc
              have h1 : hasRedTouchingRightSpine a2 = false := by grind
              have h2 : hasRedTouchingLeftSpine b1 = false := by grind
              simp [hasRedTouchingRightSpine, hasRedTouchingLeftSpine, hred, h1, h2]
            | T cbc b' z vz c' =>
              cases cbc with
              | R =>
                simp only [Option.some.injEq] at h; subst h
                simp only [isRed] at hbc ⊢
                simp only [hasRedTouchingRightSpine, hasRedTouchingLeftSpine]
                grind
              | B =>
                have hred := isRed_balLeft_TB (by rfl) h
                simp only [isRed] at hbc
                have h1 : hasRedTouchingRightSpine a2 = false := by grind
                have h2 : hasRedTouchingLeftSpine b1 = false := by grind
                simp [hasRedTouchingRightSpine, hasRedTouchingLeftSpine, hred, h1, h2]

/-! ## Section 2: Bug soundness (BS) — unconditional, no `Lib/Sf` theorems -/

private theorem cbh_left {c : Color} {l r : Tree} {k v : Int}
    (h : consistentBlackHeight (T c l k v r) = true) : consistentBlackHeight l = true :=
  ((consistentBlackHeight_T_iff c l k v r).mp h).1

private theorem cbh_right {c : Color} {l r : Tree} {k v : Int}
    (h : consistentBlackHeight (T c l k v r) = true) : consistentBlackHeight r = true :=
  ((consistentBlackHeight_T_iff c l k v r).mp h).2.1

/-- `balLeft` preserves black-height inconsistency of its left argument. -/
private theorem balLeft_bad_l {l r o : Tree} {k v : Int}
    (hl : consistentBlackHeight l = false)
    (h : RBT.Sf.balLeft l k v r = some o) :
    consistentBlackHeight o = false := by
  cases hok : consistentBlackHeight o with
  | false => rfl
  | true =>
    exfalso
    unfold RBT.Sf.balLeft at h
    split at h
    · next _ _ _ a x vx b =>
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ha, hb, hab⟩ := (consistentBlackHeight_T_iff B a x vx b).mp (cbh_left hok)
      have : consistentBlackHeight (T R a x vx b) = true :=
        (consistentBlackHeight_T_iff R a x vx b).mpr ⟨ha, hb, hab⟩
      grind
    · next hnotR =>
      simp only [Option.some.injEq] at h; subst h
      unfold RBT.Sf.balance at hok
      split at hok
      · exact hnotR _ _ _ _ rfl
      · exact hnotR _ _ _ _ rfl
      · have := cbh_left (cbh_left hok); grind
      · have := cbh_left (cbh_left hok); grind
      · have := cbh_left hok; grind
    · simp only [Bind.bind, Option.bind] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h; subst h
        have := cbh_left (cbh_left hok); grind
    · simp at h

/-- `balRight` preserves black-height inconsistency of its right argument. -/
private theorem balRight_bad_r {l r o : Tree} {k v : Int}
    (hr : consistentBlackHeight r = false)
    (h : RBT.Sf.balRight l k v r = some o) :
    consistentBlackHeight o = false := by
  cases hok : consistentBlackHeight o with
  | false => rfl
  | true =>
    exfalso
    unfold RBT.Sf.balRight at h
    split at h
    · next b y vy c =>
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ha, hb, hab⟩ := (consistentBlackHeight_T_iff B b y vy c).mp (cbh_right hok)
      have : consistentBlackHeight (T R b y vy c) = true :=
        (consistentBlackHeight_T_iff R b y vy c).mpr ⟨ha, hb, hab⟩
      grind
    · next hnotR =>
      simp only [Option.some.injEq] at h; subst h
      unfold RBT.Sf.balance at hok
      split at hok
      · have := cbh_right (cbh_right hok); grind
      · have := cbh_right (cbh_right hok); grind
      · exact hnotR _ _ _ _ rfl
      · exact hnotR _ _ _ _ rfl
      · have := cbh_right hok; grind
    · simp only [Bind.bind, Option.bind] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h; subst h
        have := cbh_right (cbh_right hok); grind
    · simp at h

/-- `balLeft` on a red-rooted left child whose black height already equals the right child's
breaks `consistentBlackHeight`. -/
private theorem balLeft_red_tall {l r o : Tree} {k v : Int}
    (hl : isRed l = true) (hb : bh l = bh r)
    (h : RBT.Sf.balLeft l k v r = some o) :
    consistentBlackHeight o = false := by
  cases l with
  | E => simp [isRed] at hl
  | T cl l1 lk lv l2 =>
    cases cl with
    | B => simp [isRed] at hl
    | R =>
      simp only [RBT.Sf.balLeft, Option.some.injEq] at h; subst h
      cases hok : consistentBlackHeight (T R (T B l1 lk lv l2) k v r) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨_, _, heq⟩ := (consistentBlackHeight_T_iff R _ _ _ _).mp hok
        simp [bh] at hb heq; omega

/-- `balRight` on a red-rooted right child whose black height already equals the left child's
breaks `consistentBlackHeight`. -/
private theorem balRight_red_tall {l r o : Tree} {k v : Int}
    (hr : isRed r = true) (hb : bh l = bh r)
    (h : RBT.Sf.balRight l k v r = some o) :
    consistentBlackHeight o = false := by
  cases r with
  | E => simp [isRed] at hr
  | T cr r1 rk rv r2 =>
    cases cr with
    | B => simp [isRed] at hr
    | R =>
      have ho : o = T R l k v (T B r1 rk rv r2) := by
        cases l with
        | E => simp [RBT.Sf.balRight] at h; exact h.symm
        | T cl _ _ _ l2 =>
          cases cl with
          | B => simp [RBT.Sf.balRight] at h; exact h.symm
          | R =>
            cases l2 with
            | E => simp [RBT.Sf.balRight] at h; exact h.symm
            | T c2 _ _ _ _ => cases c2 <;> (simp [RBT.Sf.balRight] at h; exact h.symm)
      subst ho
      cases hok : consistentBlackHeight (T R l k v (T B r1 rk rv r2)) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨_, _, heq⟩ := (consistentBlackHeight_T_iff R _ _ _ _).mp hok
        simp [bh] at hb heq; omega

/-- `balLeft l k v (T B bc bk bv b2)` preserves black-height inconsistency of a non-red `bc`. -/
private theorem balLeft_TB_bad_bc {l bc b2 o : Tree} {k v bk bv : Int}
    (hbc_nr : isRed bc = false) (hbc_bad : consistentBlackHeight bc = false)
    (h : RBT.Sf.balLeft l k v (T B bc bk bv b2) = some o) :
    consistentBlackHeight o = false := by
  cases hok : consistentBlackHeight o with
  | false => rfl
  | true =>
    exfalso
    cases l with
    | T cl l1 lk lv l2 =>
      cases cl with
      | R =>
        simp only [RBT.Sf.balLeft, Option.some.injEq] at h; subst h
        have := cbh_left (cbh_right hok); grind
      | B =>
        simp only [RBT.Sf.balLeft, Option.some.injEq] at h; subst h
        unfold RBT.Sf.balance at hok
        split at hok
        · simp_all
        · simp_all
        · simp_all [isRed]
        · have := cbh_right (cbh_left hok); grind
        · have := cbh_left (cbh_right hok); grind
    | E =>
      simp only [RBT.Sf.balLeft, Option.some.injEq] at h; subst h
      unfold RBT.Sf.balance at hok
      split at hok
      · simp_all
      · simp_all
      · simp_all [isRed]
      · have := cbh_right (cbh_left hok); grind
      · have := cbh_left (cbh_right hok); grind

/-- `balLeft l k v (T B bc bk bv b2)` preserves black-height consistency when all pieces are
consistent with matching black heights (`bc` not red-rooted). -/
private theorem balLeft_TB_good {l bc b2 o : Tree} {k v bk bv : Int}
    (hl : consistentBlackHeight l = true)
    (hbc : consistentBlackHeight bc = true)
    (hb2 : consistentBlackHeight b2 = true)
    (h1 : bh bc = bh b2) (h2 : bh l = bh b2)
    (h : RBT.Sf.balLeft l k v (T B bc bk bv b2) = some o) :
    consistentBlackHeight o = true ∧ bh o = bh l + 1 := by
  have htr : consistentBlackHeight (T R bc bk bv b2) = true :=
    (consistentBlackHeight_T_iff R bc bk bv b2).mpr ⟨hbc, hb2, h1⟩
  have hbh : bh l = bh (T R bc bk bv b2) := by simp [bh]; omega
  have hbal : ∀ (l' r' : Tree),
      consistentBlackHeight l' = true → consistentBlackHeight r' = true → bh l' = bh r' →
      consistentBlackHeight (RBT.Sf.balance B l' k v r') = true ∧
        bh (RBT.Sf.balance B l' k v r') = bh l' + 1 := by
    intro l' r' hl' hr' hlr
    unfold RBT.Sf.balance
    split <;> (simp only [consistentBlackHeight_T_iff, bh] at hl' hr' hlr ⊢; grind)
  cases l with
  | E =>
    simp only [RBT.Sf.balLeft, Option.some.injEq] at h; subst h
    exact hbal E (T R bc bk bv b2) hl htr hbh
  | T cl l1 lk lv l2 =>
    cases cl with
    | R =>
      simp only [RBT.Sf.balLeft, Option.some.injEq] at h; subst h
      obtain ⟨hl1, hl2, hbl⟩ := (consistentBlackHeight_T_iff R l1 lk lv l2).mp hl
      refine ⟨?_, by simp [bh]⟩
      rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff, consistentBlackHeight_T_iff]
      exact ⟨⟨hl1, hl2, hbl⟩, ⟨hbc, hb2, h1⟩, by simp [bh] at h1 h2 ⊢; omega⟩
    | B =>
      simp only [RBT.Sf.balLeft, Option.some.injEq] at h; subst h
      exact hbal (T B l1 lk lv l2) (T R bc bk bv b2) hl htr hbh

/-- Helper: if `T R b' z vz c'` is black-height inconsistent and `bh a1 = bh b2`, then
`T R (T B a1 ak av b') z vz (T B c' bk bv b2)` is also black-height inconsistent. -/
private theorem bad_split_RR {a1 b' c' b2 : Tree} {ak av z vz bk bv : Int}
    (hbad : consistentBlackHeight (T R b' z vz c') = false)
    (heq : bh a1 = bh b2) :
    consistentBlackHeight (T R (T B a1 ak av b') z vz (T B c' bk bv b2)) = false := by
  cases hok : consistentBlackHeight (T R (T B a1 ak av b') z vz (T B c' bk bv b2)) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨hl, hr, _⟩ := (consistentBlackHeight_T_iff R _ _ _ _).mp hok
    obtain ⟨_, hb', h1⟩ := (consistentBlackHeight_T_iff B _ _ _ _).mp hl
    obtain ⟨hc', _, h2⟩ := (consistentBlackHeight_T_iff B _ _ _ _).mp hr
    have : consistentBlackHeight (T R b' z vz c') = true :=
      (consistentBlackHeight_T_iff R b' z vz c').mpr ⟨hb', hc', by omega⟩
    grind

/-- Complete black-height and root-color characterization of `Sb._join` on valid equal-black-height
trees whenever it returns `some j` (no fuel bound needed). -/
private theorem join_sb_spec (f : Nat) :
    ∀ {a b j : Tree},
      consistentBlackHeight a = true → consistentBlackHeight b = true → bh a = bh b →
      noRedRed a = true → noRedRed b = true →
      RBT.Sb_miscolor_join_1._join a b f = some j →
      isRed j = (hasRedTouchingRightSpine a || hasRedTouchingLeftSpine b) ∧
      (hasFacingRedPair false a b = false → consistentBlackHeight j = true ∧ bh j = bh a) ∧
      (hasFacingRedPair false a b = true → hasFacingRedPair true a b = false →
        consistentBlackHeight j = true ∧ bh j = bh a + 1 ∧ isRed j = true) ∧
      (hasFacingRedPair true a b = true → consistentBlackHeight j = false) := by
  induction f with
  | zero => intro a b j _ _ _ _ _ h; simp [RBT.Sb_miscolor_join_1._join] at h
  | succ f ih =>
    intro a b j ha hb hab ca cb h
    cases a with
    | E =>
      simp only [RBT.Sb_miscolor_join_1._join, Option.some.injEq] at h; subst h
      have hred : isRed b = hasRedTouchingLeftSpine b := by
        cases b with
        | E => rfl
        | T cb' _ _ _ _ => cases cb' with | R => rfl | B => simp [bh] at hab
      refine ⟨by simp [hasRedTouchingRightSpine, hred], fun _ => ⟨hb, hab.symm⟩,
        fun hf => by simp [hasFacingRedPair_E_left] at hf,
        fun ht => by simp [hasFacingRedPair_E_left] at ht⟩
    | T ca' a1 ak av a2 =>
      cases b with
      | E =>
        have hca : ca' = R := by
          cases ca' with | R => rfl | B => simp [bh] at hab
        subst hca
        simp only [RBT.Sb_miscolor_join_1._join, Option.some.injEq] at h; subst h
        refine ⟨rfl, fun _ => ⟨ha, rfl⟩,
          fun hf => by simp [hasFacingRedPair_E_right] at hf,
          fun ht => by simp [hasFacingRedPair_E_right] at ht⟩
      | T cb' b1 bk bv b2 =>
        cases ca' <;> cases cb'
        · -- R, R (the mutated arm)
          obtain ⟨ha1, ha2, hba⟩ := (consistentBlackHeight_T_iff R a1 ak av a2).mp ha
          obtain ⟨hb1, hb2, hbb⟩ := (consistentBlackHeight_T_iff R b1 bk bv b2).mp hb
          obtain ⟨_, _, _, ca2⟩ := (noRedRed_T_R a1 ak av a2).mp ca
          obtain ⟨_, _, cb1, _⟩ := (noRedRed_T_R b1 bk bv b2).mp cb
          have hbh : bh a2 = bh b1 := by simp [bh] at hab; omega
          obtain ⟨hpair_t, hpair_f⟩ := hasFacingRedPair_RR ha hb hab ca cb
          simp only [RBT.Sb_miscolor_join_1._join] at h
          cases hj : RBT.Sb_miscolor_join_1._join a2 b1 f with
          | none => simp [hj] at h
          | some bc =>
            obtain ⟨ih_r, ih_no, ih_top, ih_in⟩ := ih ha2 hb1 hbh ca2 cb1 hj
            simp only [hj] at h
            cases bc with
            | E =>
              simp only [Option.some.injEq] at h; subst h
              have hnr : hasRedTouchingRightSpine a2 = false ∧ hasRedTouchingLeftSpine b1 = false := by
                simp only [isRed] at ih_r; grind
              refine ⟨rfl, ?_, ?_, ?_⟩
              · intro hf
                rw [hpair_f, hnr.1, hnr.2] at hf
                obtain ⟨_, hbc_bh⟩ := ih_no (by simpa using hf)
                refine ⟨?_, rfl⟩
                rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff]
                exact ⟨ha1, ⟨rfl, hb2, by simp [bh] at hbc_bh hba hbb hab ⊢; omega⟩,
                  by simp [bh] at hbc_bh hba hbb hab ⊢; omega⟩
              · intro hf ht
                rw [hpair_f, hnr.1, hnr.2] at hf
                rw [hpair_t] at ht
                simp [ht] at hf
              · intro ht
                rw [hpair_t] at ht
                cases hinner : hasFacingRedPair true a2 b1 with
                | true =>
                  have := ih_in hinner; simp [consistentBlackHeight, blackHeightGo] at this
                | false =>
                  have ⟨_, _, hr⟩ := ih_top ht hinner; simp [isRed] at hr
            | T cbc b' z vz c' =>
              cases cbc with
              | R =>
                simp only [Option.some.injEq] at h; subst h
                have htouch : (hasRedTouchingRightSpine a2 || hasRedTouchingLeftSpine b1) = true := by
                  simpa [isRed] using ih_r.symm
                refine ⟨rfl, ?_, ?_, ?_⟩
                · intro hf
                  rw [hpair_f, htouch] at hf; simp at hf
                · intro _ ht
                  rw [hpair_t] at ht
                  obtain ⟨hbc_h, hbc_bh⟩ := ih_no ht
                  obtain ⟨hb', hc', hbc'⟩ := (consistentBlackHeight_T_iff R b' z vz c').mp hbc_h
                  refine ⟨?_, rfl, rfl⟩
                  rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff,
                    consistentBlackHeight_T_iff]
                  exact ⟨⟨ha1, hb', by simp [bh] at hbc_bh hba ⊢; omega⟩,
                    ⟨hc', hb2, by simp [bh] at hbc_bh hba hbb hab hbc' ⊢; omega⟩,
                    by simp [bh] at hbc_bh hba hbb hab hbc' ⊢; omega⟩
                · intro ht
                  rw [hpair_t] at ht
                  cases hinner : hasFacingRedPair true a2 b1 with
                  | true =>
                    exact bad_split_RR (ih_in hinner) (by simp [bh] at hba hbb hab; omega)
                  | false =>
                    obtain ⟨_, hbc_bh, _⟩ := ih_top ht hinner
                    cases hok : consistentBlackHeight
                        (T R (T B a1 ak av b') z vz (T B c' bk bv b2)) with
                    | false => rfl
                    | true =>
                      exfalso
                      obtain ⟨hl, _, _⟩ := (consistentBlackHeight_T_iff R _ _ _ _).mp hok
                      obtain ⟨_, _, heq⟩ := (consistentBlackHeight_T_iff B _ _ _ _).mp hl
                      simp [bh] at hbc_bh hba; omega
              | B =>
                simp only [Option.some.injEq] at h; subst h
                have hnr : hasRedTouchingRightSpine a2 = false ∧ hasRedTouchingLeftSpine b1 = false := by
                  simp only [isRed] at ih_r; grind
                refine ⟨rfl, ?_, ?_, ?_⟩
                · intro hf
                  rw [hpair_f, hnr.1, hnr.2] at hf
                  obtain ⟨hbc_h, hbc_bh⟩ := ih_no (by simpa using hf)
                  refine ⟨?_, rfl⟩
                  rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff]
                  exact ⟨ha1, ⟨hbc_h, hb2, by simp [bh] at hbc_bh hba hbb hab ⊢; omega⟩,
                    by simp [bh] at hbc_bh hba hbb hab ⊢; omega⟩
                · intro hf ht
                  rw [hpair_f, hnr.1, hnr.2] at hf
                  rw [hpair_t] at ht
                  simp [ht] at hf
                · intro ht
                  rw [hpair_t] at ht
                  cases hinner : hasFacingRedPair true a2 b1 with
                  | true =>
                    have hbad := ih_in hinner
                    cases hok : consistentBlackHeight
                        (T R a1 ak av (T R (T B b' z vz c') bk bv b2)) with
                    | false => rfl
                    | true =>
                      exfalso
                      have : consistentBlackHeight (T B b' z vz c') = true := cbh_left (cbh_right hok)
                      grind
                  | false =>
                    have ⟨_, _, hr⟩ := ih_top ht hinner; simp [isRed] at hr
        · -- R, B
          obtain ⟨ha1, ha2, hba⟩ := (consistentBlackHeight_T_iff R a1 ak av a2).mp ha
          obtain ⟨_, _, _, ca2⟩ := (noRedRed_T_R a1 ak av a2).mp ca
          have hbh : bh a2 = bh (T B b1 bk bv b2) := by simp [bh] at hab ⊢; omega
          have hpf := hasFacingRedPair_RB ha hb hab ca false
          have hpt := hasFacingRedPair_RB ha hb hab ca true
          simp only [RBT.Sb_miscolor_join_1._join] at h
          cases hj : RBT.Sb_miscolor_join_1._join a2 (T B b1 bk bv b2) f with
          | none => simp [hj] at h
          | some t' =>
            obtain ⟨_, ih_no, ih_top, ih_in⟩ := ih ha2 hb hbh ca2 cb hj
            simp only [hj, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
            refine ⟨rfl, ?_, ?_, ?_⟩
            · intro hf
              rw [hpf] at hf
              obtain ⟨ht_h, ht_bh⟩ := ih_no hf
              exact ⟨(consistentBlackHeight_T_iff R a1 ak av t').mpr ⟨ha1, ht_h, by omega⟩, rfl⟩
            · intro hf ht
              rw [hpf] at hf; rw [hpt] at ht; grind
            · intro ht
              rw [hpt] at ht
              cases hinner : hasFacingRedPair true a2 (T B b1 bk bv b2) with
              | true =>
                have hbad := ih_in hinner
                cases hok : consistentBlackHeight (T R a1 ak av t') with
                | false => rfl
                | true =>
                  exfalso
                  simp only [consistentBlackHeight_T_iff] at hok; grind
              | false =>
                obtain ⟨_, ht_bh, _⟩ := ih_top ht hinner
                cases hok : consistentBlackHeight (T R a1 ak av t') with
                | false => rfl
                | true =>
                  exfalso
                  obtain ⟨_, _, heq⟩ := (consistentBlackHeight_T_iff R a1 ak av t').mp hok
                  omega
        · -- B, R
          obtain ⟨hb1, hb2, hbb⟩ := (consistentBlackHeight_T_iff R b1 bk bv b2).mp hb
          obtain ⟨_, _, cb1, _⟩ := (noRedRed_T_R b1 bk bv b2).mp cb
          have hbh : bh (T B a1 ak av a2) = bh b1 := by simp [bh] at hab ⊢; omega
          have hpf := hasFacingRedPair_BR ha hab false
          have hpt := hasFacingRedPair_BR ha hab true
          simp only [RBT.Sb_miscolor_join_1._join] at h
          cases hj : RBT.Sb_miscolor_join_1._join (T B a1 ak av a2) b1 f with
          | none => simp [hj] at h
          | some t' =>
            obtain ⟨_, ih_no, ih_top, ih_in⟩ := ih ha hb1 hbh ca cb1 hj
            simp only [hj, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
            refine ⟨by simp [isRed, hasRedTouchingLeftSpine], ?_, ?_, ?_⟩
            · intro hf
              rw [hpf] at hf
              obtain ⟨ht_h, ht_bh⟩ := ih_no hf
              exact ⟨(consistentBlackHeight_T_iff R t' bk bv b2).mpr ⟨ht_h, hb2, by omega⟩,
                by simp [bh, ht_bh]⟩
            · intro hf ht
              rw [hpf] at hf; rw [hpt] at ht; grind
            · intro ht
              rw [hpt] at ht
              cases hinner : hasFacingRedPair true (T B a1 ak av a2) b1 with
              | true =>
                have hbad := ih_in hinner
                cases hok : consistentBlackHeight (T R t' bk bv b2) with
                | false => rfl
                | true =>
                  exfalso
                  simp only [consistentBlackHeight_T_iff] at hok; grind
              | false =>
                obtain ⟨_, ht_bh, _⟩ := ih_top ht hinner
                cases hok : consistentBlackHeight (T R t' bk bv b2) with
                | false => rfl
                | true =>
                  exfalso
                  obtain ⟨_, _, heq⟩ := (consistentBlackHeight_T_iff R t' bk bv b2).mp hok
                  omega
        · -- B, B
          obtain ⟨ha1, ha2, hba⟩ := (consistentBlackHeight_T_iff B a1 ak av a2).mp ha
          obtain ⟨hb1, hb2, hbb⟩ := (consistentBlackHeight_T_iff B b1 bk bv b2).mp hb
          obtain ⟨_, ca2⟩ := (noRedRed_T_B a1 ak av a2).mp ca
          obtain ⟨cb1, _⟩ := (noRedRed_T_B b1 bk bv b2).mp cb
          have hbh : bh a2 = bh b1 := by simp [bh] at hab; omega
          have hpf := hasFacingRedPair_BB ha (b1 := b1) (bk := bk) (bv := bv) (b2 := b2) false
          have hpt := hasFacingRedPair_BB ha (b1 := b1) (bk := bk) (bv := bv) (b2 := b2) true
          simp only [RBT.Sb_miscolor_join_1._join] at h
          cases hj : RBT.Sb_miscolor_join_1._join a2 b1 f with
          | none => simp [hj] at h
          | some bc =>
            obtain ⟨ih_r, ih_no, ih_top, ih_in⟩ := ih ha2 hb1 hbh ca2 cb1 hj
            simp only [hj] at h
            cases bc with
            | E =>
              dsimp only at h
              rw [sb_balLeft_eq] at h
              have hred := isRed_balLeft_TB rfl h
              have hnr : hasRedTouchingRightSpine a2 = false ∧ hasRedTouchingLeftSpine b1 = false := by
                simp only [isRed] at ih_r; grind
              refine ⟨by simp [hasRedTouchingRightSpine, hasRedTouchingLeftSpine, hred, hnr.1, hnr.2],
                ?_, ?_, ?_⟩
              · intro hf
                rw [hpf] at hf
                obtain ⟨hbc_h, hbc_bh⟩ := ih_no hf
                exact balLeft_TB_good ha1 hbc_h hb2 (by omega) (by omega) h
              · intro hf ht; rw [hpf] at hf; rw [hpt] at ht; grind
              · intro ht
                rw [hpt] at ht
                cases hinner : hasFacingRedPair true a2 b1 with
                | true => exact balLeft_TB_bad_bc rfl (ih_in hinner) h
                | false => have ⟨_, _, hr⟩ := ih_top ht hinner; simp [isRed] at hr
            | T cbc b' z vz c' =>
              cases cbc with
              | R =>
                simp only [Option.some.injEq] at h; subst h
                have htouch : (hasRedTouchingRightSpine a2 || hasRedTouchingLeftSpine b1) = true := by
                  simpa [isRed] using ih_r.symm
                refine ⟨by simp only [isRed, hasRedTouchingRightSpine, hasRedTouchingLeftSpine]; grind,
                  ?_, ?_, ?_⟩
                · intro hf
                  rw [hpf] at hf
                  obtain ⟨hbc_h, hbc_bh⟩ := ih_no hf
                  obtain ⟨hb', hc', hbc'⟩ := (consistentBlackHeight_T_iff R b' z vz c').mp hbc_h
                  refine ⟨?_, rfl⟩
                  rw [consistentBlackHeight_T_iff, consistentBlackHeight_T_iff,
                    consistentBlackHeight_T_iff]
                  exact ⟨⟨ha1, hb', by simp [bh] at hbc_bh hba ⊢; omega⟩,
                    ⟨hc', hb2, by simp [bh] at hbc_bh hba hbb hab hbc' ⊢; omega⟩,
                    by simp [bh] at hbc_bh hba hbb hab hbc' ⊢; omega⟩
                · intro hf ht; rw [hpf] at hf; rw [hpt] at ht; grind
                · intro ht
                  rw [hpt] at ht
                  cases hinner : hasFacingRedPair true a2 b1 with
                  | true =>
                    exact bad_split_RR (ih_in hinner) (by omega)
                  | false =>
                    obtain ⟨_, hbc_bh, _⟩ := ih_top ht hinner
                    cases hok : consistentBlackHeight
                        (T R (T B a1 ak av b') z vz (T B c' bk bv b2)) with
                    | false => rfl
                    | true =>
                      exfalso
                      obtain ⟨hl, _, _⟩ := (consistentBlackHeight_T_iff R _ _ _ _).mp hok
                      obtain ⟨_, _, heq⟩ := (consistentBlackHeight_T_iff B _ _ _ _).mp hl
                      simp [bh] at hbc_bh; omega
              | B =>
                dsimp only at h
                rw [sb_balLeft_eq] at h
                have hred := isRed_balLeft_TB rfl h
                have hnr : hasRedTouchingRightSpine a2 = false ∧ hasRedTouchingLeftSpine b1 = false := by
                  simp only [isRed] at ih_r; grind
                refine ⟨by simp [hasRedTouchingRightSpine, hasRedTouchingLeftSpine, hred, hnr.1, hnr.2],
                  ?_, ?_, ?_⟩
                · intro hf
                  rw [hpf] at hf
                  obtain ⟨hbc_h, hbc_bh⟩ := ih_no hf
                  exact balLeft_TB_good ha1 hbc_h hb2 (by omega) (by omega) h
                · intro hf ht; rw [hpf] at hf; rw [hpt] at ht; grind
                · intro ht
                  rw [hpt] at ht
                  cases hinner : hasFacingRedPair true a2 b1 with
                  | true => exact balLeft_TB_bad_bc rfl (ih_in hinner) h
                  | false => have ⟨_, _, hr⟩ := ih_top ht hinner; simp [isRed] at hr

/-- Along `Sb.del` when `checkAtKey false k t = true`, the output is either black-height
inconsistent or (when the hit is top-level at a black root) red-rooted with the original black
height; when `checkAtKey true k t = true`, it is always black-height inconsistent. -/
private theorem del_sb_hit (k : Int) (f : Nat) :
    ∀ {t o : Tree},
      consistentBlackHeight t = true → noRedRed t = true →
      checkAtKey false k t = true →
      RBT.Sb_miscolor_join_1.del k t f = some o →
      (checkAtKey true k t = true → consistentBlackHeight o = false) ∧
      (consistentBlackHeight o = false ∨
        (colorOf t = B ∧ isRed o = true ∧ consistentBlackHeight o = true ∧ bh o = bh t)) := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro t o ht ct hh hd
    cases f with
    | zero => simp [RBT.Sb_miscolor_join_1.del] at hd
    | succ f' =>
      cases t with
      | E => simp [checkAtKey] at hh
      | T c a y vy b =>
        obtain ⟨ha, hb, hab⟩ := (consistentBlackHeight_T_iff c a y vy b).mp ht
        obtain ⟨ca, cb, hcr⟩ := (noRedRed_T_iff c a y vy b).mp ct
        by_cases hlt : k < y
        · -- go left (`delLeft`)
          simp only [checkAtKey, hlt, ite_true] at hh ⊢
          simp only [RBT.Sb_miscolor_join_1.del, hlt, ite_true] at hd
          cases f' with
          | zero => simp [RBT.Sb_miscolor_join_1.delLeft] at hd
          | succ f'' =>
            have hbad : consistentBlackHeight o = false := by
              cases a with
              | E => simp [checkAtKey] at hh
              | T ca' a1 ak av a2 =>
                cases ca' with
                | R =>
                  simp only [RBT.Sb_miscolor_join_1.delLeft, Bind.bind, Option.bind] at hd
                  cases hda : RBT.Sb_miscolor_join_1.del k (T R a1 ak av a2) f'' with
                  | none => simp [hda] at hd
                  | some oa =>
                    simp only [hda, Option.some.injEq] at hd; subst hd
                    obtain ⟨_, hra⟩ := ih f'' (by omega) ha ca hh hda
                    rcases hra with hbad | ⟨hcB, _⟩
                    · cases hok : consistentBlackHeight (T R oa y vy b) with
                      | false => rfl
                      | true =>
                        exfalso
                        simp only [consistentBlackHeight_T_iff] at hok; grind
                    · simp [colorOf] at hcB
                | B =>
                  simp only [RBT.Sb_miscolor_join_1.delLeft, Bind.bind, Option.bind] at hd
                  cases hda : RBT.Sb_miscolor_join_1.del k (T B a1 ak av a2) f'' with
                  | none => simp [hda] at hd
                  | some oa =>
                    simp only [hda, sb_balLeft_eq] at hd
                    obtain ⟨_, hra⟩ := ih f'' (by omega) ha ca hh hda
                    rcases hra with hbad | ⟨_, hred, _, hbh⟩
                    · exact balLeft_bad_l hbad hd
                    · exact balLeft_red_tall hred (by omega) hd
            exact ⟨fun _ => hbad, Or.inl hbad⟩
        · by_cases hgt : y < k
          · -- go right (`delRight`)
            simp only [checkAtKey, hlt, hgt, ite_false, ite_true] at hh ⊢
            simp only [RBT.Sb_miscolor_join_1.del, hlt, hgt, ite_false, ite_true] at hd
            cases f' with
            | zero => simp [RBT.Sb_miscolor_join_1.delRight] at hd
            | succ f'' =>
              have hbad : consistentBlackHeight o = false := by
                cases b with
                | E => simp [checkAtKey] at hh
                | T cb' b1 bk bv b2 =>
                  cases cb' with
                  | R =>
                    simp only [RBT.Sb_miscolor_join_1.delRight, Bind.bind, Option.bind] at hd
                    cases hdb : RBT.Sb_miscolor_join_1.del k (T R b1 bk bv b2) f'' with
                    | none => simp [hdb] at hd
                    | some ob =>
                      simp only [hdb, Option.some.injEq] at hd; subst hd
                      obtain ⟨_, hrb⟩ := ih f'' (by omega) hb cb hh hdb
                      rcases hrb with hbad | ⟨hcB, _⟩
                      · cases hok : consistentBlackHeight (T R a y vy ob) with
                        | false => rfl
                        | true =>
                          exfalso
                          simp only [consistentBlackHeight_T_iff] at hok; grind
                      · simp [colorOf] at hcB
                  | B =>
                    simp only [RBT.Sb_miscolor_join_1.delRight, Bind.bind, Option.bind] at hd
                    cases hdb : RBT.Sb_miscolor_join_1.del k (T B b1 bk bv b2) f'' with
                    | none => simp [hdb] at hd
                    | some ob =>
                      simp only [hdb, sb_balRight_eq] at hd
                      obtain ⟨_, hrb⟩ := ih f'' (by omega) hb cb hh hdb
                      rcases hrb with hbad | ⟨_, hred, _, hbh⟩
                      · exact balRight_bad_r hbad hd
                      · exact balRight_red_tall hred (by omega) hd
              exact ⟨fun _ => hbad, Or.inl hbad⟩
          · -- found (`join`)
            simp only [checkAtKey, hlt, hgt, ite_false] at hh ⊢
            simp only [RBT.Sb_miscolor_join_1.del, hlt, hgt, ite_false,
              RBT.Sb_miscolor_join_1.join] at hd
            obtain ⟨_, _, htop, hin⟩ := join_sb_spec fuel ha hb hab ca cb hd
            cases htr : hasFacingRedPair true a b with
            | true =>
              have hbad := hin htr
              exact ⟨fun _ => hbad, Or.inl hbad⟩
            | false =>
              obtain ⟨ho_h, ho_bh, ho_r⟩ := htop hh htr
              have hcB : c = B := by
                cases c with
                | B => rfl
                | R =>
                  obtain ⟨hba, hbb⟩ := hcr rfl
                  cases a with
                  | E => simp [hasFacingRedPair_E_left] at hh
                  | T ca' a1 ak av a2 =>
                    cases ca' with
                    | R => simp [blackRoot] at hba
                    | B =>
                      cases b with
                      | E => simp [hasFacingRedPair_E_right] at hh
                      | T cb' b1 bk bv b2 =>
                        cases cb' with
                        | R => simp [blackRoot] at hbb
                        | B =>
                          rw [hasFacingRedPair_BB ha false] at hh
                          rw [hasFacingRedPair_BB ha true] at htr
                          grind
              subst hcB
              refine ⟨fun h => by simp at h, Or.inr ⟨rfl, ho_r, ho_h, by simp [bh, ho_bh]⟩⟩

/-- **Bug soundness (BS)**: PROVED unconditionally (no fuel bound). Every valid member fails
`DeleteValid` on the buggy code. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  intro hp
  obtain ⟨_, ht, ct⟩ := (isRBT_iff x.t).mp hv
  unfold P RBT.SpecSb_miscolor_join_1.prop_DeleteValid at hp
  simp only [Valid] at hv
  simp only [implies, hv, ite_true, Holds, ne_eq, Option.some.injEq] at hp
  cases hdel : RBT.Sb_miscolor_join_1.del x.k x.t fuel with
  | none =>
    simp [RBT.Sb_miscolor_join_1.delete, hdel] at hp
  | some o =>
    simp only [RBT.Sb_miscolor_join_1.delete, hdel, Bind.bind, Option.bind] at hp
    have hcheck_f : checkAtKey false x.k x.t = true := by
      cases ht_eq : x.t with
      | E => simp [member, ht_eq, checkAtKey] at hm
      | T c a y vy b =>
        simp only [member, ht_eq, checkAtKey] at hm ⊢
        split at hm
        · next hlt => simpa [hlt] using hm
        · split at hm
          · next hlt hgt => simpa [hlt, hgt] using hm
          · next hlt hgt =>
            simp only [hlt, hgt, ite_false]
            rw [hasFacingRedPair_eq_true_iff] at hm ⊢
            obtain ⟨p, hp', q, hq', heq, hor, _⟩ := hm
            exact ⟨p, hp', q, hq', heq, hor, Or.inl rfl⟩
    obtain ⟨hbad, _⟩ := del_sb_hit x.k fuel ht ct hcheck_f hdel
    have hcb : consistentBlackHeight o = false := hbad hm
    have hisrbt : isRBT (RBT.Sb_miscolor_join_1.blacken o) = false := by
      simp [isRBT, consistentBlackHeight_blacken_iff, hcb]
    exact hp hisrbt

/-! ## Section 3: Fix correctness (FC) — restricted to fuel bound, refuted without it -/

/-- **Fix correctness (FC)** (RESTRICTED to `2 * Sf.size x.t < fuel`): every valid member passes
`DeleteValid` on the correct code. -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true)
    (hf : 2 * RBT.Sf.size x.t < fuel) : Pf x := by
  unfold Pf
  rw [RBT.SpecSf.prop_DeleteValid_valid hv hf x.k]
  simp [Holds]

/-! ### Minimal 8-node witness (shared between FS refutation and FC fuel witness) -/

/-- Minimal 8-node valid RBT where deleting the root `k = 4` triggers the mutated `(R, R)` arm
only at the top level of `_join`, so `member = false` while `Sb` and `Sf` produce different trees. -/
def fsWitness : Input where
  t := T B
    (T R (T B E 0 0 E) 1 0 (T B (T R E 2 0 E) 3 0 E))
    4 0
    (T R (T B E 5 0 E) 6 0 (T B E 7 0 E))
  k := 4

/-- Full all-black BST of black height `h` with keys in `[lo, lo + 2^h - 1)`. -/
def fullBlack : Nat → Int → Tree
  | 0, _ => E
  | h + 1, lo =>
    let mid := lo + (2 : Int) ^ h - 1
    T B (fullBlack h lo) mid 0 (fullBlack h (mid + 1))

private theorem fullBlack_inv (h : Nat) :
    ∀ (lo : Int),
      isBST (fullBlack h lo) = true ∧
      consistentBlackHeight (fullBlack h lo) = true ∧
      bh (fullBlack h lo) = h ∧
      noRedRed (fullBlack h lo) = true ∧
      (∀ kv ∈ toList (fullBlack h lo), lo ≤ kv.1 ∧ kv.1 < lo + (2 : Int) ^ h - 1) := by
  induction h with
  | zero =>
    intro lo
    simp [fullBlack, isBST, consistentBlackHeight, blackHeightGo, bh, noRedRed, toList]
  | succ h ih =>
    intro lo
    have hpow : (1 : Int) ≤ (2 : Int) ^ h := by
      clear ih; induction h with
      | zero => omega
      | succ n ihn => rw [Int.pow_succ]; omega
    have hpow2 : (2 : Int) ^ (h + 1) = (2 : Int) ^ h + (2 : Int) ^ h := by
      rw [Int.pow_succ]; omega
    obtain ⟨hl_bst, hl_ch, hl_bh, hl_nr, hl_keys⟩ := ih lo
    obtain ⟨hr_bst, hr_ch, hr_bh, hr_nr, hr_keys⟩ := ih (lo + (2 : Int) ^ h - 1 + 1)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [fullBlack, isBST_T_iff]
      refine ⟨hl_bst, hr_bst, ?_, ?_⟩
      · intro kv hkv; exact (hl_keys kv hkv).2
      · intro kv hkv; have := (hr_keys kv hkv).1; omega
    · rw [fullBlack, consistentBlackHeight_T_iff]
      exact ⟨hl_ch, hr_ch, by omega⟩
    · simp [fullBlack, bh, hl_bh]
    · rw [fullBlack, noRedRed_T_B]
      exact ⟨hl_nr, hr_nr⟩
    · intro kv hkv
      simp only [fullBlack, toList, List.append_assoc, List.singleton_append,
        List.mem_append, List.mem_cons] at hkv
      rcases hkv with hkv | rfl | hkv
      · have ⟨h1, h2⟩ := hl_keys kv hkv; omega
      · omega
      · have ⟨h1, h2⟩ := hr_keys kv hkv; omega

/-- Upper bound for keys in `leftChain d`, also used as the root key of `leftChain (d + 1)`. -/
def chainBound : Nat → Int
  | 0 => 8
  | d + 1 => chainBound d + (2 : Int) ^ (d + 2)

/-- Valid RBT of black height `d + 2` placing `fsWitness.t` at left-spine depth `d`. -/
def leftChain : Nat → Tree
  | 0 => fsWitness.t
  | d + 1 => T B (leftChain d) (chainBound d) 0 (fullBlack (d + 2) (chainBound d + 1))

private theorem chainBound_ge_8 (d : Nat) : 8 ≤ chainBound d := by
  induction d with
  | zero => simp [chainBound]
  | succ d ih =>
    have hpos : (0 : Int) ≤ (2 : Int) ^ (d + 2) := by
      clear ih; induction d with
      | zero => decide
      | succ n ihn => rw [Int.pow_succ]; omega
    simp only [chainBound]; omega

private theorem leftChain_inv (d : Nat) :
    isRBT (leftChain d) = true ∧
    bh (leftChain d) = d + 2 ∧
    (∀ kv ∈ toList (leftChain d), kv.1 < chainBound d) := by
  induction d with
  | zero =>
    refine ⟨by decide, rfl, ?_⟩
    have hev : every (fun y => decide (y < 8)) fsWitness.t = true := by decide
    intro kv hkv
    have := (every_eq_true (fun y => decide (y < 8)) fsWitness.t).mp hev kv hkv
    simpa [chainBound] using this
  | succ d ih =>
    obtain ⟨hl_rbt, hl_bh, hl_keys⟩ := ih
    obtain ⟨hl_bst, hl_ch, hl_nr⟩ := (isRBT_iff _).mp hl_rbt
    obtain ⟨hr_bst, hr_ch, hr_bh, hr_nr, hr_keys⟩ := fullBlack_inv (d + 2) (chainBound d + 1)
    have hpos : (1 : Int) ≤ (2 : Int) ^ (d + 2) := by
      clear hl_rbt hl_bh hl_keys hl_bst hl_ch hl_nr hr_bst hr_ch hr_bh hr_nr hr_keys
      induction d with
      | zero => decide
      | succ n ihn => rw [Int.pow_succ]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [isRBT_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [leftChain, isBST_T_iff]
        refine ⟨hl_bst, hr_bst, hl_keys, fun kv hkv => ?_⟩
        have := (hr_keys kv hkv).1; omega
      · rw [leftChain, consistentBlackHeight_T_iff]
        exact ⟨hl_ch, hr_ch, by omega⟩
      · rw [leftChain, noRedRed_T_B]
        exact ⟨hl_nr, hr_nr⟩
    · simp [leftChain, bh, hl_bh]
    · intro kv hkv
      simp only [leftChain, toList, List.append_assoc, List.singleton_append,
        List.mem_append, List.mem_cons] at hkv
      simp only [chainBound]
      rcases hkv with hkv | rfl | hkv
      · have := hl_keys kv hkv; omega
      · omega
      · have := (hr_keys kv hkv).2; omega

private theorem checkAtKey_leftChain (d : Nat) :
    checkAtKey false 4 (leftChain d) = true := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hlt : (4 : Int) < chainBound d := by have := chainBound_ge_8 d; omega
    rw [leftChain, checkAtKey]
    simp [hlt, ih]

private theorem sf_del_leftChain_none (d : Nat) :
    RBT.Sf.del 4 (leftChain d) (2 * d) = none := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlt : (4 : Int) < chainBound d := by have := chainBound_ge_8 d; omega
    have h2 : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
    rw [h2, leftChain, RBT.Sf.del]
    simp only [hlt, ite_true]
    cases hlc : leftChain d with
    | E => rw [hlc] at ih; simp [RBT.Sf.delLeft, ih]
    | T cl a1 ak av a2 =>
      cases cl with
      | R => rw [hlc] at ih; simp [RBT.Sf.delLeft, ih]
      | B => rw [hlc] at ih; simp [RBT.Sf.delLeft, ih]

private theorem sb_del_leftChain_none (d : Nat) :
    RBT.Sb_miscolor_join_1.del 4 (leftChain d) (2 * d) = none := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlt : (4 : Int) < chainBound d := by have := chainBound_ge_8 d; omega
    have h2 : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
    rw [h2, leftChain, RBT.Sb_miscolor_join_1.del]
    simp only [hlt, ite_true]
    cases hlc : leftChain d with
    | E => rw [hlc] at ih; simp [RBT.Sb_miscolor_join_1.delLeft, ih]
    | T cl a1 ak av a2 =>
      cases cl with
      | R => rw [hlc] at ih; simp [RBT.Sb_miscolor_join_1.delLeft, ih]
      | B => rw [hlc] at ih; simp [RBT.Sb_miscolor_join_1.delLeft, ih]

/-- Symbolic valid member of depth 50000 (`fuel / 2`) on which both `Sf.delete` and `Sb.delete`
exhaust fuel and return `none`. -/
def fcWitness : Input where
  t := leftChain 50000
  k := 4

private theorem fcWitness_valid : Valid fcWitness :=
  (leftChain_inv 50000).1

private theorem member_leftChain_pos : ∀ (d : Nat), 0 < d →
    member { t := leftChain d, k := 4 } = true
  | 0, hd => by omega
  | d + 1, _ => by
    have hlt : (4 : Int) < chainBound d := by have := chainBound_ge_8 d; omega
    rw [member, leftChain, checkAtKey]
    simp [hlt, checkAtKey_leftChain]

private theorem fcWitness_member : member fcWitness = true :=
  member_leftChain_pos 50000 (by omega)

private theorem not_Pf_of_del_none {t : Tree} {k : Int}
    (hv : isRBT t = true) (hd : RBT.Sf.del k t fuel = none) :
    ¬ Pf ⟨t, k⟩ := by
  intro hpf
  unfold Pf RBT.SpecSf.prop_DeleteValid at hpf
  simp only [implies, hv, ite_true, RBT.Sf.delete, hd, Bind.bind, Option.bind, Holds] at hpf
  exact hpf rfl

/-- Without the fuel hypothesis, **FC is REFUTED**: `fcWitness` is a valid member on which
`Sf.delete` exhausts fuel (`fuel = 100000 = 2 * 50000`) and fails `DeleteValid`. -/
theorem fix_correctness_refuted_without_fuel :
    ∃ x, Valid x ∧ member x = true ∧ ¬ Pf x := by
  refine ⟨fcWitness, fcWitness_valid, fcWitness_member, ?_⟩
  have hfuel2 : fuel = 2 * 50000 := by decide
  have hnone : RBT.Sf.del 4 (leftChain 50000) fuel = none := by
    rw [hfuel2]; exact sf_del_leftChain_none 50000
  exact not_Pf_of_del_none fcWitness_valid hnone

/-! ## Section 4: Fix soundness (FS) — refuted by minimal concrete witness -/

/-- **Fix soundness (FS)**: REFUTED by the minimal 8-node witness `fsWitness`, where deleting the
root key triggers the miscolored `(R, R)` arm only at the top level and `blacken` masks the bug. -/
theorem fix_soundness_refuted :
    ∃ x, Valid x ∧ member x = false ∧ Sb x.k x.t ≠ Sf x.k x.t :=
  ⟨fsWitness, show isRBT fsWitness.t = true by decide, by decide, by decide⟩

/-! ## Section 5: FS quantification — exact pure-input footprint `r_fp` -/

/-- Pure input condition for the exact footprint: `k` does not occur at a node whose facing spines
contain a matching-black-height red pair (at any height, including the root's children) with a
touching red node below it. -/
def r_fp (x : Input) : Prop := checkAtKey false x.k x.t = false

/-- Off `hasFacingRedPair false`, `Sb._join` and `Sf._join` agree for any fuel. -/
private theorem join_eq_of_no_hit (f : Nat) :
    ∀ {a b : Tree},
      consistentBlackHeight a = true → consistentBlackHeight b = true → bh a = bh b →
      noRedRed a = true → noRedRed b = true →
      hasFacingRedPair false a b = false →
      RBT.Sb_miscolor_join_1._join a b f = RBT.Sf._join a b f := by
  induction f with
  | zero => intro a b _ _ _ _ _ _; rfl
  | succ f ih =>
    intro a b ha hb hab ca cb hno
    cases a with
    | E => rfl
    | T ca' a1 ak av a2 =>
      cases b with
      | E => cases ca' <;> rfl
      | T cb' b1 bk bv b2 =>
        cases ca' <;> cases cb'
        · -- R, R
          obtain ⟨_, ha2, _⟩ := (consistentBlackHeight_T_iff R a1 ak av a2).mp ha
          obtain ⟨hb1, _, _⟩ := (consistentBlackHeight_T_iff R b1 bk bv b2).mp hb
          obtain ⟨_, _, _, ca2⟩ := (noRedRed_T_R a1 ak av a2).mp ca
          obtain ⟨_, _, cb1, _⟩ := (noRedRed_T_R b1 bk bv b2).mp cb
          have hbh : bh a2 = bh b1 := by simp [bh] at hab; omega
          have hpf := (hasFacingRedPair_RR ha hb hab ca cb).2
          rw [hpf] at hno
          have htouch : (hasRedTouchingRightSpine a2 || hasRedTouchingLeftSpine b1) = false := by
            grind
          have hsub : hasFacingRedPair false a2 b1 = false := by grind
          simp only [RBT.Sb_miscolor_join_1._join, RBT.Sf._join, ih ha2 hb1 hbh ca2 cb1 hsub]
          cases hj : RBT.Sf._join a2 b1 f with
          | none => rfl
          | some bc =>
            have hnr := isRed_sf_join f ha2 hb1 hbh hj
            rw [htouch] at hnr
            cases bc with
            | E => rfl
            | T cbc _ _ _ _ =>
              cases cbc with
              | R => simp [isRed] at hnr
              | B => rfl
        · -- R, B
          obtain ⟨_, ha2, _⟩ := (consistentBlackHeight_T_iff R a1 ak av a2).mp ha
          obtain ⟨_, _, _, ca2⟩ := (noRedRed_T_R a1 ak av a2).mp ca
          have hbh : bh a2 = bh (T B b1 bk bv b2) := by simp [bh] at hab ⊢; omega
          rw [hasFacingRedPair_RB ha hb hab ca false] at hno
          simp only [RBT.Sb_miscolor_join_1._join, RBT.Sf._join, ih ha2 hb hbh ca2 cb hno]
        · -- B, R
          obtain ⟨hb1, _, _⟩ := (consistentBlackHeight_T_iff R b1 bk bv b2).mp hb
          obtain ⟨_, _, cb1, _⟩ := (noRedRed_T_R b1 bk bv b2).mp cb
          have hbh : bh (T B a1 ak av a2) = bh b1 := by simp [bh] at hab ⊢; omega
          rw [hasFacingRedPair_BR ha hab false] at hno
          simp only [RBT.Sb_miscolor_join_1._join, RBT.Sf._join, ih ha hb1 hbh ca cb1 hno]
        · -- B, B
          obtain ⟨_, ha2, _⟩ := (consistentBlackHeight_T_iff B a1 ak av a2).mp ha
          obtain ⟨hb1, _, _⟩ := (consistentBlackHeight_T_iff B b1 bk bv b2).mp hb
          obtain ⟨_, ca2⟩ := (noRedRed_T_B a1 ak av a2).mp ca
          obtain ⟨cb1, _⟩ := (noRedRed_T_B b1 bk bv b2).mp cb
          have hbh : bh a2 = bh b1 := by simp [bh] at hab; omega
          rw [hasFacingRedPair_BB ha false] at hno
          simp only [RBT.Sb_miscolor_join_1._join, RBT.Sf._join, ih ha2 hb1 hbh ca2 cb1 hno]
          cases RBT.Sf._join a2 b1 f with
          | none => rfl
          | some bc =>
            cases bc with
            | E => exact sb_balLeft_eq ..
            | T cbc _ _ _ _ => cases cbc with | R => rfl | B => exact sb_balLeft_eq ..

/-- Off `checkAtKey false k t`, `Sb.del` and `Sf.del` agree for any fuel. -/
private theorem del_eq_of_no_hit (k : Int) (f : Nat) :
    ∀ {t : Tree},
      consistentBlackHeight t = true → noRedRed t = true →
      checkAtKey false k t = false →
      RBT.Sb_miscolor_join_1.del k t f = RBT.Sf.del k t f := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro t ht ct hno
    cases f with
    | zero => rfl
    | succ f' =>
      cases t with
      | E => rfl
      | T c a y vy b =>
        obtain ⟨ha, hb, hab⟩ := (consistentBlackHeight_T_iff c a y vy b).mp ht
        obtain ⟨ca, cb, _⟩ := (noRedRed_T_iff c a y vy b).mp ct
        by_cases hlt : k < y
        · simp only [checkAtKey, hlt, ite_true] at hno
          simp only [RBT.Sb_miscolor_join_1.del, RBT.Sf.del, hlt, ite_true]
          cases f' with
          | zero => rfl
          | succ f'' =>
            cases a with
            | E =>
              simp only [RBT.Sb_miscolor_join_1.delLeft, RBT.Sf.delLeft,
                ih f'' (by omega) ha ca hno]
            | T ca' a1 ak av a2 =>
              cases ca' with
              | R =>
                simp only [RBT.Sb_miscolor_join_1.delLeft, RBT.Sf.delLeft,
                  ih f'' (by omega) ha ca hno]
              | B =>
                simp only [RBT.Sb_miscolor_join_1.delLeft, RBT.Sf.delLeft,
                  ih f'' (by omega) ha ca hno, Bind.bind, Option.bind]
                cases RBT.Sf.del k (T B a1 ak av a2) f'' with
                | none => rfl
                | some t' => exact sb_balLeft_eq ..
        · by_cases hgt : y < k
          · simp only [checkAtKey, hlt, hgt, ite_false, ite_true] at hno
            simp only [RBT.Sb_miscolor_join_1.del, RBT.Sf.del, hlt, hgt, ite_false, ite_true]
            cases f' with
            | zero => rfl
            | succ f'' =>
              cases b with
              | E =>
                simp only [RBT.Sb_miscolor_join_1.delRight, RBT.Sf.delRight,
                  ih f'' (by omega) hb cb hno]
              | T cb' b1 bk bv b2 =>
                cases cb' with
                | R =>
                  simp only [RBT.Sb_miscolor_join_1.delRight, RBT.Sf.delRight,
                    ih f'' (by omega) hb cb hno]
                | B =>
                  simp only [RBT.Sb_miscolor_join_1.delRight, RBT.Sf.delRight,
                    ih f'' (by omega) hb cb hno, Bind.bind, Option.bind]
                  cases RBT.Sf.del k (T B b1 bk bv b2) f'' with
                  | none => rfl
                  | some t' => exact sb_balRight_eq ..
          · simp only [checkAtKey, hlt, hgt, ite_false] at hno
            simp only [RBT.Sb_miscolor_join_1.del, RBT.Sf.del, hlt, hgt, ite_false,
              RBT.Sb_miscolor_join_1.join, RBT.Sf.join]
            exact join_eq_of_no_hit fuel ha hb hab ca cb hno

/-- **Exact footprint (sound direction)**: PROVED unconditionally (no fuel bound, no `Lib/Sf`). -/
theorem footprint_sound (x : Input) (hv : Valid x) (hr : r_fp x) :
    Sb x.k x.t = Sf x.k x.t := by
  obtain ⟨_, ht, ct⟩ := (isRBT_iff x.t).mp hv
  unfold Sb Sf RBT.Sb_miscolor_join_1.delete RBT.Sf.delete
  rw [del_eq_of_no_hit x.k fuel ht ct hr]
  cases RBT.Sf.del x.k x.t fuel with
  | none => rfl
  | some t' => simp [Bind.bind, Option.bind, sb_blacken_eq]

/-- Structural characterization of the root-only gap `¬ r_fp x ∧ member x = false`. -/
private theorem root_case_of_not_member_not_r_fp {x : Input} (hv : Valid x)
    (hm : member x = false) (hr : checkAtKey false x.k x.t = true) :
    ∃ a1 ak av a2 b1 bk bv b2 vy,
      x.t = T B (T R a1 ak av a2) x.k vy (T R b1 bk bv b2) ∧
      (hasRedTouchingRightSpine a2 || hasRedTouchingLeftSpine b1) = true ∧
      hasFacingRedPair false a2 b1 = false := by
  obtain ⟨_, ht, ct⟩ := (isRBT_iff x.t).mp hv
  cases ht_eq : x.t with
  | E => simp [ht_eq, checkAtKey] at hr
  | T c l y vy r =>
    rw [ht_eq] at ht ct
    obtain ⟨hl, hr', hbh⟩ := (consistentBlackHeight_T_iff c l y vy r).mp ht
    obtain ⟨cl, cr, hcr⟩ := (noRedRed_T_iff c l y vy r).mp ct
    simp only [member, ht_eq, checkAtKey] at hm
    simp only [ht_eq, checkAtKey] at hr
    by_cases hlt : x.k < y
    · simp [hlt] at hm hr; grind
    · by_cases hgt : y < x.k
      · simp [hlt, hgt] at hm hr; grind
      · have hky : y = x.k := by omega
        subst hky
        simp only [hlt, ite_false] at hm hr
        cases l with
        | E => simp [hasFacingRedPair_E_left] at hr
        | T cl' a1 ak av a2 =>
          cases r with
          | E => simp [hasFacingRedPair_E_right] at hr
          | T cr' b1 bk bv b2 =>
            cases cl' <;> cases cr'
            · -- R, R
              have hcB : c = B := by
                cases c with
                | B => rfl
                | R => obtain ⟨hbl, _⟩ := hcr rfl; simp [blackRoot] at hbl
              subst hcB
              obtain ⟨hpt, hpf⟩ := hasFacingRedPair_RR hl hr' hbh cl cr
              rw [hpt] at hm
              rw [hpf, hm, Bool.or_false] at hr
              exact ⟨a1, ak, av, a2, b1, bk, bv, b2, vy, rfl, hr, hm⟩
            · -- R, B
              rw [hasFacingRedPair_RB hl hr' hbh cl true] at hm
              rw [hasFacingRedPair_RB hl hr' hbh cl false] at hr
              grind
            · -- B, R
              rw [hasFacingRedPair_BR hl hbh true] at hm
              rw [hasFacingRedPair_BR hl hbh false] at hr
              grind
            · -- B, B
              rw [hasFacingRedPair_BB hl true] at hm
              rw [hasFacingRedPair_BB hl false] at hr
              grind

/-- Explicit unfolding of `Sf.delete` at a root whose children are both red (avoids reducing `fuel`). -/
private theorem root_sf_delete (a1 a2 b1 b2 : Tree) (ak av bk bv k vy : Int) :
    Sf k (T B (T R a1 ak av a2) k vy (T R b1 bk bv b2)) =
      match RBT.Sf._join a2 b1 99999 with
      | none => none
      | some (T R b' z vz c') => some (T B (T R a1 ak av b') z vz (T R c' bk bv b2))
      | some bc => some (T B a1 ak av (T R bc bk bv b2)) := by
  have hfuel : fuel = 99999 + 1 := rfl
  unfold Sf RBT.Sf.delete
  rw [hfuel, RBT.Sf.del]
  simp only [Int.lt_irrefl, ite_false]
  rw [RBT.Sf.join, hfuel, RBT.Sf._join]
  cases RBT.Sf._join a2 b1 99999 with
  | none => rfl
  | some bc => cases bc with | E => rfl | T c _ _ _ _ => cases c <;> rfl

/-- Explicit unfolding of `Sb.delete` at a root whose children are both red (avoids reducing `fuel`). -/
private theorem root_sb_delete (a1 a2 b1 b2 : Tree) (ak av bk bv k vy : Int) :
    Sb k (T B (T R a1 ak av a2) k vy (T R b1 bk bv b2)) =
      match RBT.Sb_miscolor_join_1._join a2 b1 99999 with
      | none => none
      | some (T R b' z vz c') => some (T B (T B a1 ak av b') z vz (T B c' bk bv b2))
      | some bc => some (T B a1 ak av (T R bc bk bv b2)) := by
  have hfuel : fuel = 99999 + 1 := rfl
  unfold Sb RBT.Sb_miscolor_join_1.delete
  rw [hfuel, RBT.Sb_miscolor_join_1.del]
  simp only [Int.lt_irrefl, ite_false]
  rw [RBT.Sb_miscolor_join_1.join, hfuel, RBT.Sb_miscolor_join_1._join]
  cases RBT.Sb_miscolor_join_1._join a2 b1 99999 with
  | none => rfl
  | some bc => cases bc with | E => rfl | T c _ _ _ _ => cases c <;> rfl

/-- **Exact footprint (exact direction)** (RESTRICTED to `2 * Sf.size x.t < fuel`): off `r_fp`,
the buggy and correct code produce different outputs. -/
theorem footprint_exact (x : Input) (hv : Valid x) (hf : 2 * RBT.Sf.size x.t < fuel)
    (hr : ¬ r_fp x) : Sb x.k x.t ≠ Sf x.k x.t := by
  have hhr : checkAtKey false x.k x.t = true := by unfold r_fp at hr; grind
  cases hm : member x with
  | true =>
    intro heq
    have hnsb : ¬ P x := bug_soundness x hv hm
    have hsf : Pf x := fix_correctness x hv hm hf
    apply hnsb
    unfold P RBT.SpecSb_miscolor_join_1.prop_DeleteValid
    change Holds (isRBT x.t -=> match Sb x.k x.t with | none => false | some t' => isRBT t')
    rw [heq]
    exact hsf
  | false =>
    intro heq
    obtain ⟨a1, ak, av, a2, b1, bk, bv, b2, vy, ht_eq, htouch, hno⟩ :=
      root_case_of_not_member_not_r_fp hv hm hhr
    obtain ⟨_, ht, ct⟩ := (isRBT_iff x.t).mp hv
    rw [ht_eq] at ht ct hf
    obtain ⟨hl, hr', hbh⟩ := (consistentBlackHeight_T_iff B _ _ _ _).mp ht
    obtain ⟨_, ha2, _⟩ := (consistentBlackHeight_T_iff R a1 ak av a2).mp hl
    obtain ⟨hb1, _, _⟩ := (consistentBlackHeight_T_iff R b1 bk bv b2).mp hr'
    obtain ⟨cl, cr⟩ := (noRedRed_T_B _ _ _ _).mp ct
    obtain ⟨_, _, _, ca2⟩ := (noRedRed_T_R a1 ak av a2).mp cl
    obtain ⟨_, _, cb1, _⟩ := (noRedRed_T_R b1 bk bv b2).mp cr
    have hbh2 : bh a2 = bh b1 := by simp [bh] at hbh; omega
    have hsize : RBT.Sf.size a2 + RBT.Sf.size b1 < 99999 := by
      simp [RBT.Sf.size, fuel] at hf; omega
    obtain ⟨bc, hj, _, _, _, _⟩ := RBT.Sf.join_inv 99999 hsize ha2 hb1 hbh2 ca2 cb1
    have hbc_red : isRed bc = true := by
      rw [isRed_sf_join 99999 ha2 hb1 hbh2 hj, htouch]
    have hjeq : RBT.Sb_miscolor_join_1._join a2 b1 99999 = RBT.Sf._join a2 b1 99999 :=
      join_eq_of_no_hit 99999 ha2 hb1 hbh2 ca2 cb1 hno
    cases bc with
    | E => simp [isRed] at hbc_red
    | T cbc b' z vz c' =>
      cases cbc with
      | B => simp [isRed] at hbc_red
      | R =>
        rw [ht_eq, root_sb_delete, root_sf_delete, hjeq, hj] at heq
        simp at heq

/-- Exact equivalence for the footprint under the fuel bound. -/
theorem footprint_iff (x : Input) (hv : Valid x) (hf : 2 * RBT.Sf.size x.t < fuel) :
    Sb x.k x.t = Sf x.k x.t ↔ r_fp x := by
  constructor
  · intro heq
    cases hr : checkAtKey false x.k x.t with
    | false => exact hr
    | true => exact absurd heq (footprint_exact x hv hf (by unfold r_fp; grind))
  · exact footprint_sound x hv

/-- Without the fuel bound, `footprint_exact` is REFUTED: on `fcWitness`, `¬ r_fp` holds yet both
`Sb` and `Sf` return `none`. -/
theorem footprint_exact_refuted_without_fuel :
    ∃ x, Valid x ∧ ¬ r_fp x ∧ Sb x.k x.t = Sf x.k x.t := by
  refine ⟨fcWitness, fcWitness_valid, ?_, ?_⟩
  · intro hr
    have htr : checkAtKey false 4 (leftChain 50000) = true := checkAtKey_leftChain 50000
    change checkAtKey false 4 (leftChain 50000) = false at hr
    grind
  · have hfuel2 : fuel = 2 * 50000 := rfl
    have hsb : RBT.Sb_miscolor_join_1.del 4 (leftChain 50000) fuel = none := by
      rw [hfuel2]; exact sb_del_leftChain_none 50000
    have hsf : RBT.Sf.del 4 (leftChain 50000) fuel = none := by
      rw [hfuel2]; exact sf_del_leftChain_none 50000
    simp [fcWitness, Sb, Sf, RBT.Sb_miscolor_join_1.delete, RBT.Sf.delete, hsb, hsf]

/-- Footprint vs `b`: every member is in the footprint (`b ⊆ ¬ r_fp`). -/
theorem not_r_fp_of_member (x : Input) (hm : member x = true) : ¬ r_fp x := by
  intro hr
  unfold r_fp at hr
  cases ht : x.t with
  | E => simp [member, ht, checkAtKey] at hm
  | T c a y vy b =>
    simp only [member, ht, checkAtKey] at hm
    simp only [ht, checkAtKey] at hr
    split at hm
    · next hlt => simp [hlt] at hr; grind
    · split at hm
      · next hlt hgt => simp [hlt, hgt] at hr; grind
      · next hlt hgt =>
        simp only [hlt, hgt, ite_false] at hr
        rw [hasFacingRedPair_eq_true_iff] at hm
        obtain ⟨p, hp, q, hq, heq, hor, _⟩ := hm
        have : hasFacingRedPair false a b = true :=
          (hasFacingRedPair_eq_true_iff false a b).mpr ⟨p, hp, q, hq, heq, hor, Or.inl rfl⟩
        grind

/-- Footprint vs `b`: the footprint strictly contains `b` (`¬ r_fp ⊄ b`), witnessed by `fsWitness`. -/
theorem not_r_fp_not_member :
    ∃ x, Valid x ∧ ¬ r_fp x ∧ member x = false :=
  ⟨fsWitness, show isRBT fsWitness.t = true by decide,
    show checkAtKey false fsWitness.k fsWitness.t ≠ false by decide, by decide⟩

/-! ## Section 6: FS quantification — projection `α`, factoring lemma, and collateral characterization -/

/-- Output projection `α`: the in-order bindings and RBT validity of a `some` result. -/
def alpha (o : Option Tree) : Option (List (Int × Int) × Bool) :=
  o.map fun t' => (toList t', isRBT t')

/-- `DeleteValid` expressed as a single predicate of the output of `delete`. -/
def deleteValidOut (t : Tree) (o : Option Tree) : Option Bool :=
  isRBT t -=>
    match o with
    | none => false
    | some t' => isRBT t'

theorem P_iff_deleteValidOut (x : Input) :
    P x ↔ Holds (deleteValidOut x.t (Sb x.k x.t)) := Iff.rfl

theorem Pf_iff_deleteValidOut (x : Input) :
    Pf x ↔ Holds (deleteValidOut x.t (Sf x.k x.t)) := Iff.rfl

/-- **Factoring lemma**: `DeleteValid` reads `delete`'s output only through `α`. -/
theorem deleteValidOut_congr_alpha (t : Tree) {o1 o2 : Option Tree}
    (h : alpha o1 = alpha o2) :
    deleteValidOut t o1 = deleteValidOut t o2 := by
  cases o1 <;> cases o2 <;> simp_all [alpha, deleteValidOut]

theorem P_iff_Pf_of_alpha (x : Input) (h : alpha (Sb x.k x.t) = alpha (Sf x.k x.t)) :
    P x ↔ Pf x := by
  rw [P_iff_deleteValidOut, Pf_iff_deleteValidOut, deleteValidOut_congr_alpha x.t h]

/-- Whenever `balLeft l k v (T B bc bk bv b2)` returns a red-rooted tree `T R b' z vz c'`, both
children `b'` and `c'` are black-rooted. -/
private theorem balLeft_TB_black_children {l bc b2 b' c' : Tree} {k v bk bv z vz : Int}
    (h : RBT.Sf.balLeft l k v (T B bc bk bv b2) = some (T R b' z vz c')) :
    blackRoot b' = true ∧ blackRoot c' = true := by
  unfold RBT.Sf.balLeft at h
  split at h
  · simp only [Option.some.injEq, Tree.T.injEq] at h
    rcases h with ⟨_, rfl, _, _, rfl⟩; exact ⟨rfl, rfl⟩
  · simp only [Option.some.injEq] at h
    unfold RBT.Sf.balance at h
    split at h
    · simp only [Tree.T.injEq] at h; rcases h with ⟨_, rfl, _, _, rfl⟩; exact ⟨rfl, rfl⟩
    · simp only [Tree.T.injEq] at h; rcases h with ⟨_, rfl, _, _, rfl⟩; exact ⟨rfl, rfl⟩
    · simp only [Tree.T.injEq] at h; rcases h with ⟨_, rfl, _, _, rfl⟩; exact ⟨rfl, rfl⟩
    · simp only [Tree.T.injEq] at h; rcases h with ⟨_, rfl, _, _, rfl⟩; exact ⟨rfl, rfl⟩
    · simp at h
  · simp_all
  · simp at h

/-- When `Sf._join` on two black-rooted trees returns a red-rooted tree `T R b' z vz c'`,
both children `b'` and `c'` are black-rooted (no invariants, induction, or `Lib/Sf` needed). -/
private theorem sf_join_black_children {a b b' c' : Tree} {z vz : Int} {f : Nat}
    (ha : blackRoot a = true) (hb : blackRoot b = true)
    (hj : RBT.Sf._join a b f = some (T R b' z vz c')) :
    blackRoot b' = true ∧ blackRoot c' = true := by
  cases f with
  | zero => simp [RBT.Sf._join] at hj
  | succ f' =>
    cases a with
    | E => simp only [RBT.Sf._join, Option.some.injEq] at hj; subst hj; simp [blackRoot] at hb
    | T ca a1 ak av a2 =>
      cases ca with
      | R => simp [blackRoot] at ha
      | B =>
        cases b with
        | E => simp [RBT.Sf._join] at hj
        | T cb b1 bk bv b2 =>
          cases cb with
          | R => simp [blackRoot] at hb
          | B =>
            simp only [RBT.Sf._join] at hj
            cases hinner : RBT.Sf._join a2 b1 f' with
            | none => simp [hinner] at hj
            | some bc =>
              simp only [hinner] at hj
              cases bc with
              | E => exact balLeft_TB_black_children hj
              | T cbc _ _ _ _ =>
                cases cbc with
                | R =>
                  simp only [Option.some.injEq, Tree.T.injEq] at hj
                  rcases hj with ⟨_, rfl, _, _, rfl⟩; exact ⟨rfl, rfl⟩
                | B => exact balLeft_TB_black_children hj

/-- **Fix soundness under projection `α`**: PROVED unconditionally (no fuel bound, no `Lib/Sf`).
On every valid non-member, `Sb` and `Sf` agree on `(toList, isRBT)`. -/
theorem fix_soundness_alpha (x : Input) (hv : Valid x) (hm : member x = false) :
    alpha (Sb x.k x.t) = alpha (Sf x.k x.t) := by
  cases hr : checkAtKey false x.k x.t with
  | false =>
    rw [footprint_sound x hv hr]
  | true =>
    obtain ⟨a1, ak, av, a2, b1, bk, bv, b2, vy, ht_eq, _, hno⟩ :=
      root_case_of_not_member_not_r_fp hv hm hr
    obtain ⟨_, ht, ct⟩ := (isRBT_iff x.t).mp hv
    rw [ht_eq] at ht ct
    obtain ⟨hl, hr', hbh⟩ := (consistentBlackHeight_T_iff B _ _ _ _).mp ht
    obtain ⟨_, ha2, _⟩ := (consistentBlackHeight_T_iff R a1 ak av a2).mp hl
    obtain ⟨hb1, _, _⟩ := (consistentBlackHeight_T_iff R b1 bk bv b2).mp hr'
    obtain ⟨cl, cr⟩ := (noRedRed_T_B _ _ _ _).mp ct
    obtain ⟨hba1, hba2, _, ca2⟩ := (noRedRed_T_R a1 ak av a2).mp cl
    obtain ⟨hbb1, hbb2, cb1, _⟩ := (noRedRed_T_R b1 bk bv b2).mp cr
    have hbh2 : bh a2 = bh b1 := by simp [bh] at hbh; omega
    have hjeq : RBT.Sb_miscolor_join_1._join a2 b1 99999 = RBT.Sf._join a2 b1 99999 :=
      join_eq_of_no_hit 99999 ha2 hb1 hbh2 ca2 cb1 hno
    rw [ht_eq, root_sb_delete, root_sf_delete, hjeq]
    cases hj : RBT.Sf._join a2 b1 99999 with
    | none => rfl
    | some bc =>
      cases bc with
      | E => rfl
      | T cbc b' z vz c' =>
        cases cbc with
        | B => rfl
        | R =>
          obtain ⟨hbb', hbc'⟩ := sf_join_black_children hba2 hbb1 hj
          simp only [alpha, Option.map_some, Option.some.injEq, Prod.mk.injEq]
          have htl : toList (T B (T B a1 ak av b') z vz (T B c' bk bv b2)) =
              toList (T B (T R a1 ak av b') z vz (T R c' bk bv b2)) := rfl
          refine ⟨htl, Bool.eq_iff_iff.mpr ?_⟩
          rw [isRBT_iff, isRBT_iff]
          have hbst := isBST_of_toList_eq htl
          have hch : consistentBlackHeight (T B (T B a1 ak av b') z vz (T B c' bk bv b2)) = true ↔
              consistentBlackHeight (T B (T R a1 ak av b') z vz (T R c' bk bv b2)) = true := by
            simp only [consistentBlackHeight_T_iff, bh]
            constructor <;> intro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ <;>
              exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, by omega⟩
          have hnr : noRedRed (T B (T B a1 ak av b') z vz (T B c' bk bv b2)) = true ↔
              noRedRed (T B (T R a1 ak av b') z vz (T R c' bk bv b2)) = true := by
            simp [noRedRed_T_B, noRedRed_T_R, hba1, hbb', hbc', hbb2]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hbst.mp h1, hch.mp h2, hnr.mp h3⟩,
                 fun ⟨h1, h2, h3⟩ => ⟨hbst.mpr h1, hch.mpr h2, hnr.mpr h3⟩⟩

/-- Corollary: on every valid non-member, `P` and `Pf` agree (no fuel bound, no `Lib/Sf`). -/
theorem fix_soundness_P (x : Input) (hv : Valid x) (hm : member x = false) :
    P x ↔ Pf x :=
  P_iff_Pf_of_alpha x (fix_soundness_alpha x hv hm)

/-- Characterization of `¬ r_fp \ b`: every valid non-member in the footprint is a root-only
collateral change (same `toList`, same `isRBT`, differing only in the root's two children's colors);
there is zero predicate incompleteness. -/
theorem collateral_char (x : Input) (hv : Valid x) :
    (¬ r_fp x ∧ member x = false) ↔
      (member x = false ∧
        ∃ a1 ak av a2 b1 bk bv b2 vy,
          x.t = T B (T R a1 ak av a2) x.k vy (T R b1 bk bv b2) ∧
          (hasRedTouchingRightSpine a2 || hasRedTouchingLeftSpine b1) = true ∧
          hasFacingRedPair false a2 b1 = false) := by
  constructor
  · rintro ⟨hr, hm⟩
    have hhr : checkAtKey false x.k x.t = true := by unfold r_fp at hr; grind
    exact ⟨hm, root_case_of_not_member_not_r_fp hv hm hhr⟩
  · rintro ⟨hm, a1, ak, av, a2, b1, bk, bv, b2, vy, ht_eq, htouch, _⟩
    refine ⟨?_, hm⟩
    intro hr
    obtain ⟨_, ht, ct⟩ := (isRBT_iff x.t).mp hv
    rw [ht_eq] at ht ct
    obtain ⟨hl, hr', hbh⟩ := (consistentBlackHeight_T_iff B _ _ _ _).mp ht
    obtain ⟨cl, cr⟩ := (noRedRed_T_B _ _ _ _).mp ct
    have hpf := (hasFacingRedPair_RR hl hr' hbh cl cr).2
    unfold r_fp at hr
    simp only [ht_eq, checkAtKey, Int.lt_irrefl, ite_false] at hr
    rw [hpf, htouch] at hr
    simp at hr

end RBT.Claims.miscolor_join_1
