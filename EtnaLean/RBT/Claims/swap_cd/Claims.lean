import EtnaLean.RBT.Claims.swap_cd.Pred
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/swap_cd: bug soundness, fix correctness and fix soundness

S = `insert x.k x.v x.t`. The mutant `Sb_swap_cd.balance` swaps `c` and `d` in the first
(left-left) rotation arm: `T B d z vz c` instead of `T B c z vz d`.
b = `member`: `k`'s BST search path in `t` hits a black node `z` with a non-empty right subtree
`d` and a red left child `y`, turning left at both (`k < y < z`), followed by a strictly
alternating `B, R, ..., B, R, E` search path from `y`'s left child `a` to `k`'s insertion leaf.

All three claims are proved as stated, and `fix_changes_output` shows `¬ member` is an exact
footprint of the fix on valid RBTs. Neither BS nor FS uses any correctness theorem from
`RBT.Lib.Sf` (only `RBT.Lib.Tree` / `SpecLib`).
-/

namespace RBT.Claims.swap_cd
open RBT Color Tree RBT.SpecLib Etna

/-! ## Shared root-color helpers (no `Lib.Sf` lemmas) -/

/-- The root of `t` is red. -/
def isRed : Tree → Bool
  | T R _ _ _ _ => true
  | _ => false

/-- `t` is a red node with at least one red child. -/
def isRedRed : Tree → Bool
  | T R l _ _ r => isRed l || isRed r
  | _ => false

/-! ## Bug soundness (BS) -/

theorem sb_balance_R (l : Tree) (k v : Int) (r : Tree) :
    Sb_swap_cd.balance R l k v r = T R l k v r := rfl

theorem isRed_sb_balance_B (l : Tree) (k v : Int) (r : Tree) :
    isRed (Sb_swap_cd.balance B l k v r) = (isRedRed l || isRedRed r) := by
  unfold Sb_swap_cd.balance
  split
  · rfl
  · simp [isRed, isRedRed]
  · simp [isRed, isRedRed]
  · simp [isRed, isRedRed]
  · next tl _ _ tr _ _ _ _ _ h1 h2 h3 h4 =>
    have hl : isRedRed tl = false := by
      cases tl with
      | E => rfl
      | T cl l1 lk lv l2 =>
        cases cl with
        | B => rfl
        | R =>
          simp only [isRedRed, Bool.or_eq_false_iff]
          constructor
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
    have hr : isRedRed tr = false := by
      cases tr with
      | E => rfl
      | T cr r1 rk rv r2 =>
        cases cr with
        | B => rfl
        | R =>
          simp only [isRedRed, Bool.or_eq_false_iff]
          constructor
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
    simp [isRed, hl, hr]

/-! ## Bug soundness: `alternatesPath` and `hasBadBlack` -/

/-- Along an alternating `B, R, ..., B, R, E` path, `Sb_swap_cd.ins` returns a red root
(from `B`) or a red-red violation at the root (from `R`). Needs no tree invariant. -/
theorem alternatesPath_sb_ins (k v : Int) (t : Tree) :
    (alternatesPath k B t = true → isRed (Sb_swap_cd.ins k v t) = true) ∧
    (alternatesPath k R t = true → isRedRed (Sb_swap_cd.ins k v t) = true) := by
  induction t with
  | E =>
    exact ⟨fun _ => rfl, fun h => by simp [alternatesPath] at h⟩
  | T c l x vx r ihl ihr =>
    cases c with
    | B =>
      refine ⟨fun h => ?_, fun h => by simp [alternatesPath] at h⟩
      simp only [alternatesPath] at h
      simp only [Sb_swap_cd.ins]
      split at h
      · next hlt =>
        simp only [hlt, ite_true, isRed_sb_balance_B, ihl.2 h, Bool.true_or]
      · split at h
        · next hge hgt =>
          simp only [hge, hgt, ite_false, ite_true, isRed_sb_balance_B, ihr.2 h, Bool.or_true]
        · simp at h
    | R =>
      refine ⟨fun h => by simp [alternatesPath] at h, fun h => ?_⟩
      simp only [alternatesPath] at h
      simp only [Sb_swap_cd.ins]
      split at h
      · next hlt =>
        simp only [hlt, ite_true, sb_balance_R, isRedRed, ihl.1 h, Bool.true_or]
      · split at h
        · next hge hgt =>
          simp only [hge, hgt, ite_false, ite_true, sb_balance_R, isRedRed, ihr.1 h, Bool.or_true]
        · simp at h

/-- `t` contains a black node whose BST invariant fails. -/
def hasBadBlack : Tree → Prop
  | E => False
  | T B l k v r => isBST (T B l k v r) = false ∨ hasBadBlack l ∨ hasBadBlack r
  | T R l _ _ r => hasBadBlack l ∨ hasBadBlack r

theorem isBST_eq_false_of_hasBadBlack {t : Tree} (h : hasBadBlack t) : isBST t = false := by
  induction t with
  | E => exact False.elim h
  | T c l k v r ihl ihr =>
    cases c with
    | B =>
      rcases h with h | hl | hr
      · exact h
      · cases hbst : isBST (T B l k v r) with
        | false => rfl
        | true =>
          have := ((isBST_T_iff B l k v r).mp hbst).1
          rw [ihl hl] at this; cases this
      · cases hbst : isBST (T B l k v r) with
        | false => rfl
        | true =>
          have := ((isBST_T_iff B l k v r).mp hbst).2.1
          rw [ihr hr] at this; cases this
    | R =>
      rcases h with hl | hr
      · cases hbst : isBST (T R l k v r) with
        | false => rfl
        | true =>
          have := ((isBST_T_iff R l k v r).mp hbst).1
          rw [ihl hl] at this; cases this
      · cases hbst : isBST (T R l k v r) with
        | false => rfl
        | true =>
          have := ((isBST_T_iff R l k v r).mp hbst).2.1
          rw [ihr hr] at this; cases this

theorem hasBadBlack_blacken {t : Tree} (h : hasBadBlack t) :
    hasBadBlack (Sb_swap_cd.blacken t) := by
  cases t with
  | E => exact False.elim h
  | T c l k v r =>
    cases c with
    | B => exact h
    | R => exact Or.inr h

theorem hasBadBlack_balance_left {c : Color} {l : Tree} {k v : Int} {r : Tree}
    (h : hasBadBlack l) : hasBadBlack (Sb_swap_cd.balance c l k v r) := by
  unfold Sb_swap_cd.balance
  split
  · simp only [hasBadBlack] at h ⊢
    rcases h with (ha | hb) | hc
    · exact Or.inl (Or.inr (Or.inl ha))
    · exact Or.inl (Or.inr (Or.inr hb))
    · exact Or.inr (Or.inr (Or.inr hc))
  · simp only [hasBadBlack] at h ⊢
    rcases h with ha | (hb | hc)
    · exact Or.inl (Or.inr (Or.inl ha))
    · exact Or.inl (Or.inr (Or.inr hb))
    · exact Or.inr (Or.inr (Or.inl hc))
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inl h))
  · cases c with
    | B => exact Or.inr (Or.inl h)
    | R => exact Or.inl h

theorem hasBadBlack_balance_right {c : Color} {l : Tree} {k v : Int} {r : Tree}
    (h : hasBadBlack r) : hasBadBlack (Sb_swap_cd.balance c l k v r) := by
  unfold Sb_swap_cd.balance
  split
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · simp only [hasBadBlack] at h ⊢
    rcases h with (hb | hc) | hd
    · exact Or.inl (Or.inr (Or.inr hb))
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hd))
  · simp only [hasBadBlack] at h ⊢
    rcases h with hb | (hc | hd)
    · exact Or.inl (Or.inr (Or.inr hb))
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hd))
  · cases c with
    | B => exact Or.inr (Or.inr h)
    | R => exact Or.inr h

/-- Putting a non-empty right subtree `d` of a BST node `z` on the left of `z` breaks `isBST`. -/
theorem isBST_swapped_false {d c : Tree} {z vz : Int}
    (hne : isNonEmpty d = true) (hgt : ∀ kv ∈ toList d, z < kv.1) :
    isBST (T B d z vz c) = false := by
  cases d with
  | E => simp [isNonEmpty] at hne
  | T cd dl dk dv dr =>
    cases hbst : isBST (T B (T cd dl dk dv dr) z vz c) with
    | false => rfl
    | true =>
      have hlt := ((isBST_T_iff B (T cd dl dk dv dr) z vz c).mp hbst).2.2.1
      have hmem : (dk, dv) ∈ toList (T cd dl dk dv dr) := by simp [toList]
      have h1 := hgt (dk, dv) hmem
      have h2 := hlt (dk, dv) hmem
      omega

/-- On any BST where `member` holds, `Sb_swap_cd.ins` produces a black node violating `isBST`. -/
theorem hasBadBlack_sb_ins {k v : Int} {t : Tree} (hbst : isBST t = true)
    (hm : hasLeftLeftSwapSite k t = true) : hasBadBlack (Sb_swap_cd.ins k v t) := by
  induction t with
  | E => simp [hasLeftLeftSwapSite] at hm
  | T c l z vz r ihl ihr =>
    obtain ⟨hl, hr, _, hrz⟩ := (isBST_T_iff c l z vz r).mp hbst
    simp only [hasLeftLeftSwapSite, Bool.or_eq_true] at hm
    rcases hm with hsite | hrec
    · -- Arm 1 fires at this node with non-empty `r`, building `T B r z vz c0`.
      cases c with
      | R => simp [isSwapSiteAt] at hsite
      | B =>
        cases l with
        | E => simp [isSwapSiteAt] at hsite
        | T cl a y vy c0 =>
          cases cl with
          | B => simp [isSwapSiteAt] at hsite
          | R =>
            simp only [isSwapSiteAt, Bool.and_eq_true, decide_eq_true_eq] at hsite
            obtain ⟨⟨⟨hkz, hky⟩, hne⟩, halt⟩ := hsite
            have hred : isRed (Sb_swap_cd.ins k v a) = true := (alternatesPath_sb_ins k v a).1 halt
            simp only [Sb_swap_cd.ins, hkz, hky, ite_true, sb_balance_R]
            cases hins : Sb_swap_cd.ins k v a with
            | E => rw [hins] at hred; simp [isRed] at hred
            | T ca a1 ax avx a2 =>
              cases ca with
              | B => rw [hins] at hred; simp [isRed] at hred
              | R =>
                simp only [Sb_swap_cd.balance, hasBadBlack]
                exact Or.inr (Or.inl (isBST_swapped_false hne hrz))
    · -- The swap site lies strictly below this node.
      simp only [Sb_swap_cd.ins]
      split at hrec
      · next hlt =>
        simp only [hlt, ite_true]
        exact hasBadBlack_balance_left (ihl hl hrec)
      · split at hrec
        · next hge hgt =>
          simp only [hge, hgt, ite_false, ite_true]
          exact hasBadBlack_balance_right (ihr hr hrec)
        · simp at hrec

/-- `prop_InsertValid` fails on `Sb_swap_cd` whenever `Valid x` and `member x = true`. -/
theorem sb_prop_InsertValid_fails {x : Input} (hv : Valid x) (hm : member x = true) :
    SpecSb_swap_cd.prop_InsertValid x.t x.k x.v = some false := by
  have hbst : isBST x.t = true := ((isRBT_iff x.t).mp hv).1
  have hbad : isBST (Sb_swap_cd.insert x.k x.v x.t) = false :=
    isBST_eq_false_of_hasBadBlack (hasBadBlack_blacken (hasBadBlack_sb_ins hbst hm))
  simp only [SpecSb_swap_cd.prop_InsertValid, implies, show isRBT x.t = true from hv, ite_true]
  simp [isRBT, hbad]

/-- **BS**: on any valid RBT satisfying `member`, `P` fails on the buggy code. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  intro ⟨hvalid, _, _⟩
  exact hvalid (sb_prop_InsertValid_fails hv hm)

/-! ## Fix correctness (FC) -/

/-- **FC**: `P` holds on the correct code at every valid input (`member` is not needed). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true) : Pf x :=
  ⟨by simp [Holds, SpecSf.prop_InsertValid_valid hv],
   fun k2 => by simp [Holds, SpecSf.prop_InsertPost_valid hv],
   by simp [Holds, SpecSf.prop_InsertModel_valid hv]⟩

/-! ## Fix soundness (FS) -/

theorem isRed_eq_false_of_blackRoot {t : Tree} (h : blackRoot t = true) : isRed t = false := by
  cases t with
  | E => rfl
  | T c _ _ _ _ =>
    cases c with
    | B => rfl
    | R => simp [blackRoot] at h

theorem isRedRed_eq_false_of_noRedRed {t : Tree} (h : noRedRed t = true) : isRedRed t = false := by
  cases t with
  | E => rfl
  | T c l k v r =>
    cases c with
    | B => rfl
    | R =>
      obtain ⟨hl, hr, _, _⟩ := (noRedRed_T_R l k v r).mp h
      simp [isRedRed, isRed_eq_false_of_blackRoot hl, isRed_eq_false_of_blackRoot hr]

theorem sb_blacken_eq (t : Tree) : Sb_swap_cd.blacken t = Sf.blacken t := by
  cases t <;> rfl

theorem sf_balance_R (l : Tree) (k v : Int) (r : Tree) :
    Sf.balance R l k v r = T R l k v r := rfl

theorem isRed_sf_balance_B (l : Tree) (k v : Int) (r : Tree) :
    isRed (Sf.balance B l k v r) = (isRedRed l || isRedRed r) := by
  unfold Sf.balance
  split
  · rfl
  · simp [isRed, isRedRed]
  · simp [isRed, isRedRed]
  · simp [isRed, isRedRed]
  · next tl _ _ tr _ _ _ _ _ h1 h2 h3 h4 =>
    have hl : isRedRed tl = false := by
      cases tl with
      | E => rfl
      | T cl l1 lk lv l2 =>
        cases cl with
        | B => rfl
        | R =>
          simp only [isRedRed, Bool.or_eq_false_iff]
          constructor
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
    have hr : isRedRed tr = false := by
      cases tr with
      | E => rfl
      | T cr r1 rk rv r2 =>
        cases cr with
        | B => rfl
        | R =>
          simp only [isRedRed, Bool.or_eq_false_iff]
          constructor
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
    simp [isRed, hl, hr]

theorem isRedRed_sf_balance_B (l : Tree) (k v : Int) (r : Tree) :
    isRedRed (Sf.balance B l k v r) = false := by
  unfold Sf.balance
  split <;> rfl

/-- On a tree satisfying `noRedRed`, `alternatesPath` computes the exact root-redness (for
black-rooted trees) and root red-redness of `Sf.ins`. -/
theorem sf_ins_color (k v : Int) {t : Tree} (hn : noRedRed t = true) :
    (blackRoot t = true → isRed (Sf.ins k v t) = alternatesPath k B t) ∧
    isRedRed (Sf.ins k v t) = alternatesPath k R t := by
  induction t with
  | E => exact ⟨fun _ => rfl, rfl⟩
  | T c l x vx r ihl ihr =>
    cases c with
    | B =>
      obtain ⟨hnl, hnr⟩ := (noRedRed_T_B l x vx r).mp hn
      obtain ⟨_, hl2⟩ := ihl hnl
      obtain ⟨_, hr2⟩ := ihr hnr
      constructor
      · intro _
        simp only [Sf.ins, alternatesPath]
        split
        · simp [isRed_sf_balance_B, hl2, isRedRed_eq_false_of_noRedRed hnr]
        · split
          · simp [isRed_sf_balance_B, hr2, isRedRed_eq_false_of_noRedRed hnl]
          · rfl
      · simp only [Sf.ins, alternatesPath]
        split
        · exact isRedRed_sf_balance_B _ _ _ _
        · split
          · exact isRedRed_sf_balance_B _ _ _ _
          · rfl
    | R =>
      obtain ⟨hbl, hbr, hnl, hnr⟩ := (noRedRed_T_R l x vx r).mp hn
      obtain ⟨hl1, _⟩ := ihl hnl
      obtain ⟨hr1, _⟩ := ihr hnr
      constructor
      · intro hb; simp [blackRoot] at hb
      · simp only [Sf.ins, alternatesPath]
        split
        · simp [sf_balance_R, isRedRed, hl1 hbl, isRed_eq_false_of_blackRoot hbr]
        · split
          · simp [sf_balance_R, isRedRed, hr1 hbr, isRed_eq_false_of_blackRoot hbl]
          · simp [isRedRed, isRed_eq_false_of_blackRoot hbl, isRed_eq_false_of_blackRoot hbr]

theorem eq_E_of_blackRoot_of_bh_zero {t : Tree} (hb : blackRoot t = true) (hh : bh t = 0) :
    t = E := by
  cases t with
  | E => rfl
  | T c l _ _ _ =>
    cases c with
    | R => simp [blackRoot] at hb
    | B => simp [bh] at hh

theorem sb_balance_eq_sf_balance {c : Color} {l : Tree} {k v : Int} {r : Tree}
    (h : c = B → ∀ a x vx b y vy c', l = T R (T R a x vx b) y vy c' → c' = r) :
    Sb_swap_cd.balance c l k v r = Sf.balance c l k v r := by
  unfold Sb_swap_cd.balance Sf.balance
  split
  · rw [h rfl _ _ _ _ _ _ _ rfl]
  all_goals (split <;> first | rfl | grind)

/-- Off `member`, `Sb_swap_cd.ins` and `Sf.ins` produce identical trees on any tree with
consistent black height and no red-red violation. -/
theorem sb_ins_eq_sf_ins {k v : Int} {t : Tree}
    (hbh : consistentBlackHeight t = true) (hn : noRedRed t = true)
    (hm : hasLeftLeftSwapSite k t = false) :
    Sb_swap_cd.ins k v t = Sf.ins k v t := by
  induction t with
  | E => rfl
  | T c l z vz r ihl ihr =>
    obtain ⟨hbhl, hbhr, hbh_eq⟩ := (consistentBlackHeight_T_iff c l z vz r).mp hbh
    obtain ⟨hnl, hnr, _⟩ := (noRedRed_T_iff c l z vz r).mp hn
    simp only [hasLeftLeftSwapSite, Bool.or_eq_false_iff] at hm
    obtain ⟨hsite, hrec⟩ := hm
    simp only [Sb_swap_cd.ins, Sf.ins]
    split
    · next hlt =>
      simp only [hlt, ite_true] at hrec
      rw [ihl hbhl hnl hrec]
      apply sb_balance_eq_sf_balance
      intro hc a' x' vx' b' y' vy' c' hins
      subst hc
      cases l with
      | E => simp [Sf.ins] at hins
      | T cl a y vy c0 =>
        cases cl with
        | B =>
          have hrr : isRedRed (Sf.ins k v (T B a y vy c0)) = false := by
            simpa [alternatesPath] using (sf_ins_color k v hnl).2
          rw [hins] at hrr
          simp [isRedRed, isRed] at hrr
        | R =>
          obtain ⟨hba, hbc0, hna, _⟩ := (noRedRed_T_R a y vy c0).mp hnl
          simp only [Sf.ins] at hins
          split at hins
          · next hky =>
            simp only [sf_balance_R, T.injEq] at hins
            obtain ⟨_, hins_a, _, _, hc0_eq⟩ := hins
            subst hc0_eq
            have halt : alternatesPath k B a = true := by
              have hcol := (sf_ins_color k v hna).1 hba
              rw [hins_a] at hcol
              simpa [isRed] using hcol.symm
            simp only [isSwapSiteAt, hlt, hky, decide_true, Bool.true_and, halt, Bool.and_true]
              at hsite
            have hrE : r = E := by
              cases r with
              | E => rfl
              | T _ _ _ _ _ => simp [isNonEmpty] at hsite
            subst hrE
            obtain ⟨_, _, hbh_ac0⟩ := (consistentBlackHeight_T_iff R a y vy c0).mp hbhl
            have hbh_c0 : bh c0 = 0 := by simp [bh] at hbh_eq; omega
            exact eq_E_of_blackRoot_of_bh_zero hbc0 hbh_c0
          · split at hins
            · simp only [sf_balance_R, T.injEq] at hins
              rw [hins.2.1] at hba
              simp [blackRoot] at hba
            · simp only [T.injEq] at hins
              rw [hins.2.1] at hba
              simp [blackRoot] at hba
    · split
      · next hge hgt =>
        simp only [hge, hgt, ite_false, ite_true] at hrec
        rw [ihr hbhr hnr hrec]
        apply sb_balance_eq_sf_balance
        intro _ a' x' vx' b' y' vy' c' hl
        rw [hl] at hnl
        simp [noRedRed, blackRoot] at hnl
      · rfl

/-- **FS**: on any valid RBT where `member` is false, the buggy and correct `insert` agree. -/
theorem fix_soundness (x : Input) (hv : Valid x) (hm : member x = false) :
    Sb_swap_cd.insert x.k x.v x.t = Sf.insert x.k x.v x.t := by
  obtain ⟨_, hbh, hn⟩ := (isRBT_iff x.t).mp hv
  simp only [Sb_swap_cd.insert, Sf.insert, sb_blacken_eq]
  rw [sb_ins_eq_sf_ins hbh hn hm]

/-- The footprint of the fix is exactly `member`: on every valid RBT where `member` holds,
`Sb_swap_cd.insert` and `Sf.insert` produce different trees (so `¬ member` is an exact
footprint). -/
theorem fix_changes_output (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_swap_cd.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t := by
  intro heq
  have hb := sb_prop_InsertValid_fails hv hm
  have hf := SpecSf.prop_InsertValid_valid hv x.k x.v
  simp only [SpecSb_swap_cd.prop_InsertValid, SpecSf.prop_InsertValid, heq] at hb hf
  rw [hb] at hf
  simp at hf

end RBT.Claims.swap_cd
