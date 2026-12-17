import EtnaLean.RBT.Claims.swap_bc.Pred
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/swap_bc: bug soundness, fix correctness and fix soundness

In `Sb_swap_bc.balance`, the 3rd (right-left) arm swaps the two inner subtrees `b` and `c`:
`T R (T B a x vx c) y vy (T B b z vz d)` instead of `T R (T B a x vx b) y vy (T B c z vz d)`.
On a valid RBT `t`, a recursive `ins k v s` on a black-rooted subtree `s` returns a red root iff
`alternatingPath k true s = true`, and a red-rooted subtree returns a red-red root iff
`alternatingPath k false s = true`. Thus the 3rd arm fires at a black node `T B a x vx (T R l z vz d)`
with `x < k < z` iff `alternatingPath k true l = true`. When `l = E`, `ins k v E = T R E k v E` has
`b = c = E`, so the swap is a no-op. When `l` is non-empty, `l` is black and `ins k v l` returns
`T R B1 y1 w1 (T B c1 z1 u1 d1)` with `x < y1 < z1`, so swapping `B1` and `C1` places both `x < y1`
and `z1 > y1` inside the left subtree of `y1` (`Mixed y1`), breaking `isBST`; every enclosing
`balance` and top-level `blacken` preserves the existence of such a mixed subtree (`Inv`).

* BS `bug_soundness`: on a valid member, `isBST (Sb_swap_bc.insert x.k x.v x.t) = false`, so
  `prop_InsertValid` returns `some false` and `¬ P x`. Uses only `RBT.Lib.Tree` (no `Sf` lemmas).
* FC `fix_correctness`: from `RBT.SpecSf.prop_Insert*_valid`.
* FS `fix_soundness`: on a valid non-member, `Sb_swap_bc.insert x.k x.v x.t = Sf.insert x.k x.v x.t`.
  Uses only `noRedRed` (no `Sf` correctness theorems).
* `footprint_exact`: on a valid member, `Sb_swap_bc.insert` and `Sf.insert` differ, so `¬ member`
  is the exact footprint.
-/

namespace RBT.Claims.swap_bc
open RBT Color Tree RBT.SpecLib Etna

/-! ## Root color and red-red root helpers (shared by FS and BS) -/

/-- True iff the root of a tree is red. -/
def redb : Tree → Bool
  | T R _ _ _ _ => true
  | _ => false

/-- True iff a tree is a red node with at least one red child. -/
def rrb : Tree → Bool
  | T R l _ _ r => redb l || redb r
  | _ => false

theorem redb_of_blackRoot {t : Tree} (h : blackRoot t = true) : redb t = false := by
  cases t with
  | E => rfl
  | T c _ _ _ _ =>
    cases c with
    | B => rfl
    | R => simp [blackRoot] at h

theorem rrb_of_noRedRed {t : Tree} (h : noRedRed t = true) : rrb t = false := by
  cases t with
  | E => rfl
  | T c l k v r =>
    cases c with
    | B => rfl
    | R =>
      obtain ⟨hl, hr, _, _⟩ := (noRedRed_T_R l k v r).mp h
      simp [rrb, redb_of_blackRoot hl, redb_of_blackRoot hr]

theorem rrb_eq_false_of_not_rr {t : Tree}
    (h1 : ∀ a x vx b y vy c, t = T R (T R a x vx b) y vy c → False)
    (h2 : ∀ a x vx b y vy c, t = T R a x vx (T R b y vy c) → False) : rrb t = false := by
  cases t with
  | E => rfl
  | T c l k v r =>
    cases c with
    | B => rfl
    | R =>
      cases l with
      | E => cases r with | E => rfl | T cr _ _ _ _ => cases cr <;> grind [rrb, redb]
      | T cl _ _ _ _ => cases cl <;> cases r with
        | E => grind [rrb, redb]
        | T cr _ _ _ _ => cases cr <;> grind [rrb, redb]

theorem redb_balance_sf (l : Tree) (k v : Int) (r : Tree) :
    redb (Sf.balance B l k v r) = (rrb l || rrb r) := by
  unfold Sf.balance
  split
  · simp [rrb, redb]
  · simp [rrb, redb]
  · simp [rrb, redb]
  · simp [rrb, redb]
  · next _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 =>
    simp [redb, rrb_eq_false_of_not_rr (h1 · · · · · · · rfl) (h2 · · · · · · · rfl),
      rrb_eq_false_of_not_rr (h3 · · · · · · · rfl) (h4 · · · · · · · rfl)]

theorem rrb_balance_sf (l : Tree) (k v : Int) (r : Tree) :
    rrb (Sf.balance B l k v r) = false := by
  unfold Sf.balance
  split <;> rfl

theorem redb_balance_sb (l : Tree) (k v : Int) (r : Tree) :
    redb (Sb_swap_bc.balance B l k v r) = (rrb l || rrb r) := by
  unfold Sb_swap_bc.balance
  split
  · simp [rrb, redb]
  · simp [rrb, redb]
  · simp [rrb, redb]
  · simp [rrb, redb]
  · next _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 =>
    simp [redb, rrb_eq_false_of_not_rr (h1 · · · · · · · rfl) (h2 · · · · · · · rfl),
      rrb_eq_false_of_not_rr (h3 · · · · · · · rfl) (h4 · · · · · · · rfl)]

theorem rrb_balance_sb (l : Tree) (k v : Int) (r : Tree) :
    rrb (Sb_swap_bc.balance B l k v r) = false := by
  unfold Sb_swap_bc.balance
  split <;> rfl

theorem balance_sf_R (l : Tree) (k v : Int) (r : Tree) :
    Sf.balance R l k v r = T R l k v r := rfl

theorem balance_sb_R (l : Tree) (k v : Int) (r : Tree) :
    Sb_swap_bc.balance R l k v r = T R l k v r := rfl

theorem blacken_eq (t : Tree) : Sb_swap_bc.blacken t = Sf.blacken t := by
  cases t <;> rfl

/-! ## `alternatingPath` characterizes red-root and red-red-root returns of `ins` -/

theorem alternatingPath_sf (k v : Int) {s : Tree} (h : noRedRed s = true) :
    alternatingPath k true s = (blackRoot s && redb (Sf.ins k v s)) ∧
      alternatingPath k false s = rrb (Sf.ins k v s) := by
  induction s with
  | E => simp [alternatingPath, blackRoot, Sf.ins, redb, rrb]
  | T c l x vx r ihl ihr =>
    obtain ⟨hl, hr, hcr⟩ := (noRedRed_T_iff c l x vx r).mp h
    obtain ⟨hl1, hl2⟩ := ihl hl
    obtain ⟨hr1, hr2⟩ := ihr hr
    cases c with
    | B =>
      constructor
      · simp only [alternatingPath, Bool.true_and, blackRoot, Sf.ins]
        split
        · rw [hl2, redb_balance_sf, rrb_of_noRedRed hr, Bool.or_false]
        · split
          · rw [hr2, redb_balance_sf, rrb_of_noRedRed hl, Bool.false_or]
          · rfl
      · simp only [alternatingPath, Bool.false_and, Sf.ins]
        split
        · exact (rrb_balance_sf _ _ _ _).symm
        · split
          · exact (rrb_balance_sf _ _ _ _).symm
          · rfl
    | R =>
      obtain ⟨hbl, hbr⟩ := hcr rfl
      constructor
      · simp [alternatingPath, blackRoot]
      · simp only [alternatingPath, Bool.not_false, Bool.true_and, Sf.ins]
        split
        · rw [hl1, hbl, Bool.true_and, balance_sf_R, rrb, redb_of_blackRoot hbr, Bool.or_false]
        · split
          · rw [hr1, hbr, Bool.true_and, balance_sf_R, rrb, redb_of_blackRoot hbl, Bool.false_or]
          · simp [rrb, redb_of_blackRoot hbl, redb_of_blackRoot hbr]

theorem alternatingPath_sb (k v : Int) {s : Tree} (h : noRedRed s = true) :
    alternatingPath k true s = (blackRoot s && redb (Sb_swap_bc.ins k v s)) ∧
      alternatingPath k false s = rrb (Sb_swap_bc.ins k v s) := by
  induction s with
  | E => simp [alternatingPath, blackRoot, Sb_swap_bc.ins, redb, rrb]
  | T c l x vx r ihl ihr =>
    obtain ⟨hl, hr, hcr⟩ := (noRedRed_T_iff c l x vx r).mp h
    obtain ⟨hl1, hl2⟩ := ihl hl
    obtain ⟨hr1, hr2⟩ := ihr hr
    cases c with
    | B =>
      constructor
      · simp only [alternatingPath, Bool.true_and, blackRoot, Sb_swap_bc.ins]
        split
        · rw [hl2, redb_balance_sb, rrb_of_noRedRed hr, Bool.or_false]
        · split
          · rw [hr2, redb_balance_sb, rrb_of_noRedRed hl, Bool.false_or]
          · rfl
      · simp only [alternatingPath, Bool.false_and, Sb_swap_bc.ins]
        split
        · exact (rrb_balance_sb _ _ _ _).symm
        · split
          · exact (rrb_balance_sb _ _ _ _).symm
          · rfl
    | R =>
      obtain ⟨hbl, hbr⟩ := hcr rfl
      constructor
      · simp [alternatingPath, blackRoot]
      · simp only [alternatingPath, Bool.not_false, Bool.true_and, Sb_swap_bc.ins]
        split
        · rw [hl1, hbl, Bool.true_and, balance_sb_R, rrb, redb_of_blackRoot hbr, Bool.or_false]
        · split
          · rw [hr1, hbr, Bool.true_and, balance_sb_R, rrb, redb_of_blackRoot hbl, Bool.false_or]
          · simp [rrb, redb_of_blackRoot hbl, redb_of_blackRoot hbr]

/-! ## Fix soundness (`FS`) -/

/-- `Sb_swap_bc.balance` agrees with `Sf.balance` whenever the mutated 3rd arm either does not
match or swaps two equal subtrees. -/
theorem balance_eq_of_no_swap (c : Color) (l : Tree) (k v : Int) (r : Tree)
    (h : c = B → ∀ b' y vy c' z vz d, r = T R (T R b' y vy c') z vz d → b' = c') :
    Sb_swap_bc.balance c l k v r = Sf.balance c l k v r := by
  cases c with
  | R => rfl
  | B =>
    unfold Sb_swap_bc.balance Sf.balance
    split <;> split <;> grind

theorem rrb_ins_sf_B (k v : Int) (l : Tree) (x vx : Int) (r : Tree) :
    rrb (Sf.ins k v (T B l x vx r)) = false := by
  simp only [Sf.ins]
  split
  · exact rrb_balance_sf _ _ _ _
  · split
    · exact rrb_balance_sf _ _ _ _
    · rfl

/-- Off `hasBadRLOnPath`, the buggy and correct `ins` return the exact same tree (only
`noRedRed` is needed). -/
theorem ins_eq_of_not_hasBadRLOnPath (k v : Int) {s : Tree}
    (hc : noRedRed s = true) (hm : hasBadRLOnPath k s = false) :
    Sb_swap_bc.ins k v s = Sf.ins k v s := by
  induction s with
  | E => rfl
  | T c a y vy b iha ihb =>
    obtain ⟨ha, hb, hcr⟩ := (noRedRed_T_iff c a y vy b).mp hc
    simp only [hasBadRLOnPath, Bool.or_eq_false_iff] at hm
    obtain ⟨hbad, hrec⟩ := hm
    simp only [Sb_swap_bc.ins, Sf.ins]
    split
    · next hlt =>
      simp only [hlt, ite_true] at hrec
      rw [iha ha hrec]
      apply balance_eq_of_no_swap
      intro _ b' y' vy' c' z vz d heq
      subst heq
      have hrr := rrb_of_noRedRed hb
      simp [rrb, redb] at hrr
    · split
      · next hlt hgt =>
        simp only [hlt, hgt, ite_false, ite_true] at hrec
        rw [ihb hb hrec]
        apply balance_eq_of_no_swap
        rintro rfl b' y' vy' c' z vz d heq
        cases b with
        | E => simp [Sf.ins] at heq
        | T cb l0 z0 vz0 r0 =>
          cases cb with
          | B =>
            have hrr := rrb_ins_sf_B k v l0 z0 vz0 r0
            rw [heq] at hrr
            simp [rrb, redb] at hrr
          | R =>
            obtain ⟨hbl0, hbr0, hl0, hr0⟩ := (noRedRed_T_R l0 z0 vz0 r0).mp hb
            simp only [Sf.ins] at heq
            split at heq
            · next hkz =>
              rw [balance_sf_R] at heq
              injection heq with _ hl_eq _ _ _
              cases l0 with
              | E =>
                simp only [Sf.ins] at hl_eq
                injection hl_eq with _ hb_eq _ _ hc_eq
                exact hb_eq.symm.trans hc_eq
              | T cl0 l1 lk lv l2 =>
                have halt : alternatingPath k true (T cl0 l1 lk lv l2) = true := by
                  rw [(alternatingPath_sf k v hl0).1, hbl0, hl_eq]
                  rfl
                simp only [isBadRLNode, hgt, hkz, nonEmpty, halt, decide_true, Bool.and_self] at hbad
                exact Bool.noConfusion hbad
            · split at heq
              · rw [balance_sf_R] at heq
                injection heq with _ hl_eq _ _ _
                rw [hl_eq] at hbl0
                simp [blackRoot] at hbl0
              · injection heq with _ hl_eq _ _ _
                rw [hl_eq] at hbl0
                simp [blackRoot] at hbl0
      · rfl

/-- **Fix soundness (PROVED).** On a valid input outside b, the buggy and correct inserts return
the exact same tree. -/
theorem fix_soundness (x : Input) (hv : Valid x) (hm : member x = false) :
    Sb_swap_bc.insert x.k x.v x.t = Sf.insert x.k x.v x.t := by
  have hc : noRedRed x.t = true := ((isRBT_iff x.t).mp hv).2.2
  simp only [Sb_swap_bc.insert, Sf.insert, blacken_eq]
  exact congrArg Sf.blacken (ins_eq_of_not_hasBadRLOnPath x.k x.v hc hm)

/-! ## Bug soundness (`BS`) -/

/-- Every arm of `Sb_swap_bc.balance` preserves the set of keys, hence `every p`. -/
theorem every_balance_sb (p : Int → Bool) (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    every p (Sb_swap_bc.balance c l k v r) = every p (T c l k v r) := by
  unfold Sb_swap_bc.balance
  split <;> simp only [every] <;> grind

/-- `Sb_swap_bc.ins` preserves `every p` whenever `p` holds at the inserted key. -/
theorem every_ins_sb {p : Int → Bool} {k v : Int} (hk : p k = true) {s : Tree}
    (hs : every p s = true) : every p (Sb_swap_bc.ins k v s) = true := by
  induction s with
  | E => simp [Sb_swap_bc.ins, every, hk]
  | T c l y vy r ihl ihr =>
    simp only [every, Bool.and_eq_true] at hs
    obtain ⟨⟨hy, hl⟩, hr⟩ := hs
    simp only [Sb_swap_bc.ins]
    split
    · rw [every_balance_sb]; simp [every, hy, ihl hl, hr]
    · split
      · rw [every_balance_sb]; simp [every, hy, hl, ihr hr]
      · simp [every, hy, hl, hr]

/-- A subtree `s` is mixed around `y` when it neither lies entirely `< y` nor entirely `> y`. -/
def Mixed (y : Int) (s : Tree) : Prop :=
  every (fun q => decide (q < y)) s = false ∧ every (fun q => decide (y < q)) s = false

theorem Mixed.of_left {y : Int} {c : Color} {l r : Tree} {k v : Int} (h : Mixed y l) :
    Mixed y (T c l k v r) :=
  ⟨by simp [every, h.1], by simp [every, h.2]⟩

theorem Mixed.of_right {y : Int} {c : Color} {l r : Tree} {k v : Int} (h : Mixed y r) :
    Mixed y (T c l k v r) :=
  ⟨by simp [every, h.1], by simp [every, h.2]⟩

/-- Structural BST-violation invariant preserved across all enclosing `Sb_swap_bc.balance` calls
and `blacken`. -/
def Inv : Tree → Prop
  | E => False
  | T _ l y _ r => Mixed y l ∨ Mixed y r ∨ Inv l ∨ Inv r

theorem Inv_not_isBST {t : Tree} (h : Inv t) : isBST t = false := by
  induction t with
  | E => exact False.elim h
  | T c l y vy r ihl ihr =>
    simp only [isBST]
    rcases h with ⟨hl, _⟩ | ⟨_, hr⟩ | hl | hr
    · simp [hl]
    · simp [hr]
    · simp [ihl hl]
    · simp [ihr hr]

theorem Inv_blacken_sb {t : Tree} (h : Inv t) : Inv (Sb_swap_bc.blacken t) := by
  cases t with
  | E => exact h
  | T _ _ _ _ _ => exact h

/-- If a tree is a red node with a red child, its children lie strictly on their respective sides
of its root key. -/
def RRsep : Tree → Prop
  | T R l x _ r =>
      (redb l = true ∨ redb r = true) →
        every (fun q => decide (q < x)) l = true ∧ every (fun q => decide (x < q)) r = true
  | _ => True

theorem bal_inv_l {L : Tree} {y vy : Int} {R0 : Tree} (hsep : RRsep L) (hinv : Inv L) :
    Inv (Sb_swap_bc.balance B L y vy R0) := by
  unfold Sb_swap_bc.balance
  split
  · obtain ⟨hl, hr⟩ := hsep (Or.inl rfl)
    rcases hinv with ⟨hm, _⟩ | ⟨_, hm⟩ | h | h
    · exact absurd hm (by simp [hl])
    · exact absurd hm (by simp [hr])
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · obtain ⟨hl, hr⟩ := hsep (Or.inr rfl)
    rcases hinv with ⟨hm, _⟩ | ⟨_, hm⟩ | h | h
    · exact absurd hm (by simp [hl])
    · exact absurd hm (by simp [hr])
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))
    · rcases h with hm | hm | hb | hc
      · exact Or.inl hm.of_right
      · exact Or.inr (Or.inl hm.of_left)
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hb)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hinv)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hinv)))))
  · exact Or.inr (Or.inr (Or.inl hinv))

theorem bal_inv_r {L : Tree} {y vy : Int} {R0 : Tree} (hsep : RRsep R0) (hinv : Inv R0) :
    Inv (Sb_swap_bc.balance B L y vy R0) := by
  unfold Sb_swap_bc.balance
  split
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hinv)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hinv)))))
  · obtain ⟨hl, hr⟩ := hsep (Or.inl rfl)
    rcases hinv with ⟨hm, _⟩ | ⟨_, hm⟩ | h | h
    · exact absurd hm (by simp [hl])
    · exact absurd hm (by simp [hr])
    · rcases h with hm | hm | hb | hc
      · exact Or.inr (Or.inl hm.of_left)
      · exact Or.inl hm.of_right
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hc)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · obtain ⟨hl, hr⟩ := hsep (Or.inr rfl)
    rcases hinv with ⟨hm, _⟩ | ⟨_, hm⟩ | h | h
    · exact absurd hm (by simp [hl])
    · exact absurd hm (by simp [hr])
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inr hinv))

theorem balance_sb_RRsep (l : Tree) (k v : Int) (r : Tree) :
    RRsep (Sb_swap_bc.balance B l k v r) := by
  unfold Sb_swap_bc.balance
  split <;> simp [RRsep, redb]

theorem ins_sb_RRsep (k v : Int) {s : Tree} (hb : isBST s = true) :
    RRsep (Sb_swap_bc.ins k v s) := by
  cases s with
  | E => simp [Sb_swap_bc.ins, RRsep, redb]
  | T c a y vy b =>
    simp only [isBST, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨ha, hb_gt⟩, _⟩, _⟩ := hb
    cases c with
    | B =>
      simp only [Sb_swap_bc.ins]
      split
      · exact balance_sb_RRsep _ _ _ _
      · split
        · exact balance_sb_RRsep _ _ _ _
        · trivial
    | R =>
      simp only [Sb_swap_bc.ins]
      split
      · next hlt =>
        rw [balance_sb_R]
        intro _
        exact ⟨every_ins_sb (by simp [hlt]) ha, hb_gt⟩
      · split
        · next _ hgt =>
          rw [balance_sb_R]
          intro _
          exact ⟨ha, every_ins_sb (by simp [hgt]) hb_gt⟩
        · intro _
          exact ⟨ha, hb_gt⟩

/-- Direct equations for the four rotation arms of `Sb_swap_bc.balance B`. -/
theorem balance_sb_arm1 (a : Tree) (x vx : Int) (b : Tree) (y vy : Int) (c : Tree)
    (z vz : Int) (d : Tree) :
    Sb_swap_bc.balance B (T R (T R a x vx b) y vy c) z vz d =
      T R (T B a x vx b) y vy (T B c z vz d) := rfl

theorem balance_sb_arm2 {a : Tree} (ha : redb a = false) (x vx : Int)
    (b : Tree) (y vy : Int) (c : Tree) (z vz : Int) (d : Tree) :
    Sb_swap_bc.balance B (T R a x vx (T R b y vy c)) z vz d =
      T R (T B a x vx b) y vy (T B c z vz d) := by
  cases a with
  | E => rfl
  | T ca _ _ _ _ => cases ca with | B => rfl | R => simp [redb] at ha

theorem balance_sb_arm3 {a : Tree} (ha : rrb a = false) (x vx : Int)
    (b : Tree) (y vy : Int) (c : Tree) (z vz : Int) (d : Tree) :
    Sb_swap_bc.balance B a x vx (T R (T R b y vy c) z vz d) =
      T R (T B a x vx c) y vy (T B b z vz d) := by
  unfold Sb_swap_bc.balance
  split <;> grind [rrb, redb]

theorem balance_sb_arm4 {a b : Tree} (ha : rrb a = false) (hb : redb b = false)
    (x vx y vy : Int) (c : Tree) (z vz : Int) (d : Tree) :
    Sb_swap_bc.balance B a x vx (T R b y vy (T R c z vz d)) =
      T R (T B a x vx b) y vy (T B c z vz d) := by
  unfold Sb_swap_bc.balance
  split <;> grind [rrb, redb]

/-- When `Sb_swap_bc.ins` on a valid black node returns a red tree, its right child is a black
node whose root key `z1` is strictly greater than the returned root key `y1`. -/
theorem ins_sb_B_red_shape (k v : Int) {l1 : Tree} {lk lv : Int} {l2 : Tree}
    (hb : isBST (T B l1 lk lv l2) = true) (hc : noRedRed (T B l1 lk lv l2) = true)
    (hred : redb (Sb_swap_bc.ins k v (T B l1 lk lv l2)) = true) :
    ∃ B1 y1 w1 c1 z1 u1 d1,
      Sb_swap_bc.ins k v (T B l1 lk lv l2) = T R B1 y1 w1 (T B c1 z1 u1 d1) ∧ y1 < z1 := by
  simp only [isBST, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨hl1_lt, _⟩, _⟩, hbl2⟩ := hb
  obtain ⟨hcl1, hcl2⟩ := (noRedRed_T_B l1 lk lv l2).mp hc
  simp only [Sb_swap_bc.ins] at hred ⊢
  split at hred
  · next hlt =>
    simp only [hlt, ite_true]
    have hlt_all : every (fun q => decide (q < lk)) (Sb_swap_bc.ins k v l1) = true :=
      every_ins_sb (by simp [hlt]) hl1_lt
    rw [redb_balance_sb, rrb_of_noRedRed hcl2, Bool.or_false] at hred
    cases h1 : Sb_swap_bc.ins k v l1 with
    | E => rw [h1] at hred; simp [rrb] at hred
    | T ct s1 y1 w1 s2 =>
      cases ct with
      | B => rw [h1] at hred; simp [rrb] at hred
      | R =>
        rw [h1] at hlt_all hred
        simp only [every, Bool.and_eq_true, decide_eq_true_eq] at hlt_all
        cases s1 with
        | E =>
          cases s2 with
          | E => simp [rrb, redb] at hred
          | T cs2 b1 y2 w2 c1 =>
            cases cs2 with
            | B => simp [rrb, redb] at hred
            | R =>
              simp only [every, Bool.and_eq_true, decide_eq_true_eq] at hlt_all
              exact ⟨T B E y1 w1 b1, y2, w2, c1, lk, lv, l2,
                balance_sb_arm2 rfl y1 w1 b1 y2 w2 c1 lk lv l2, hlt_all.2.1.1⟩
        | T cs1 a1 x1 v1 b1 =>
          cases cs1 with
          | R =>
            exact ⟨T B a1 x1 v1 b1, y1, w1, s2, lk, lv, l2,
              balance_sb_arm1 a1 x1 v1 b1 y1 w1 s2 lk lv l2, hlt_all.1.1⟩
          | B =>
            cases s2 with
            | E => simp [rrb, redb] at hred
            | T cs2 b2 y2 w2 c1 =>
              cases cs2 with
              | B => simp [rrb, redb] at hred
              | R =>
                simp only [every, Bool.and_eq_true, decide_eq_true_eq] at hlt_all
                exact ⟨T B (T B a1 x1 v1 b1) y1 w1 b2, y2, w2, c1, lk, lv, l2,
                  balance_sb_arm2 rfl y1 w1 b2 y2 w2 c1 lk lv l2, hlt_all.2.1.1⟩
  · next hlt =>
    simp only [hlt, ite_false]
    split at hred
    · next hgt =>
      simp only [hgt, ite_true]
      cases l2 with
      | E =>
        rw [redb_balance_sb, rrb_of_noRedRed hcl1] at hred
        simp [Sb_swap_bc.ins, rrb, redb] at hred
      | T cl2 rl rk rv rr =>
        cases cl2 with
        | B =>
          rw [redb_balance_sb, rrb_of_noRedRed hcl1] at hred
          have hrr : rrb (Sb_swap_bc.ins k v (T B rl rk rv rr)) = false := by
            simp only [Sb_swap_bc.ins]
            split
            · exact rrb_balance_sb _ _ _ _
            · split
              · exact rrb_balance_sb _ _ _ _
              · rfl
          simp [hrr] at hred
        | R =>
          simp only [isBST, Bool.and_eq_true] at hbl2
          obtain ⟨⟨⟨hrl_lt, hrr_gt⟩, _⟩, _⟩ := hbl2
          obtain ⟨hbrl, hbrr, _, _⟩ := (noRedRed_T_R rl rk rv rr).mp hcl2
          simp only [Sb_swap_bc.ins] at hred ⊢
          split at hred
          · next hkrk =>
            simp only [hkrk, ite_true, balance_sb_R] at hred ⊢
            have hlt_all : every (fun q => decide (q < rk)) (Sb_swap_bc.ins k v rl) = true :=
              every_ins_sb (by simp [hkrk]) hrl_lt
            rw [redb_balance_sb, rrb_of_noRedRed hcl1, Bool.false_or] at hred
            simp only [rrb, redb_of_blackRoot hbrr, Bool.or_false] at hred
            cases h1 : Sb_swap_bc.ins k v rl with
            | E => rw [h1] at hred; simp [redb] at hred
            | T ct b1 y1 w1 c1 =>
              cases ct with
              | B => rw [h1] at hred; simp [redb] at hred
              | R =>
                rw [h1] at hlt_all
                simp only [every, Bool.and_eq_true, decide_eq_true_eq] at hlt_all
                exact ⟨T B l1 lk lv c1, y1, w1, b1, rk, rv, rr,
                  balance_sb_arm3 (rrb_of_noRedRed hcl1) lk lv b1 y1 w1 c1 rk rv rr, hlt_all.1.1⟩
          · next hkrk =>
            simp only [hkrk, ite_false] at hred ⊢
            split at hred
            · next hrkk =>
              simp only [hrkk, ite_true, balance_sb_R] at hred ⊢
              have hgt_all : every (fun q => decide (rk < q)) (Sb_swap_bc.ins k v rr) = true :=
                every_ins_sb (by simp [hrkk]) hrr_gt
              rw [redb_balance_sb, rrb_of_noRedRed hcl1, Bool.false_or] at hred
              simp only [rrb, redb_of_blackRoot hbrl, Bool.false_or] at hred
              cases h1 : Sb_swap_bc.ins k v rr with
              | E => rw [h1] at hred; simp [redb] at hred
              | T ct c1 z1 u1 d1 =>
                cases ct with
                | B => rw [h1] at hred; simp [redb] at hred
                | R =>
                  rw [h1] at hgt_all
                  simp only [every, Bool.and_eq_true, decide_eq_true_eq] at hgt_all
                  exact ⟨T B l1 lk lv rl, rk, rv, c1, z1, u1, d1,
                    balance_sb_arm4 (rrb_of_noRedRed hcl1) (redb_of_blackRoot hbrl)
                      lk lv rk rv c1 z1 u1 d1, hgt_all.1.1⟩
            · rw [redb_balance_sb, rrb_of_noRedRed hcl1] at hred
              simp [rrb, redb_of_blackRoot hbrl, redb_of_blackRoot hbrr] at hred
    · simp [redb] at hred

/-- Any input on `hasBadRLOnPath` causes `Sb_swap_bc.ins` to produce a tree satisfying `Inv`. -/
theorem ins_sb_bad (k v : Int) {s : Tree}
    (hb : isBST s = true) (hc : noRedRed s = true) (hm : hasBadRLOnPath k s = true) :
    Inv (Sb_swap_bc.ins k v s) := by
  induction s with
  | E => simp [hasBadRLOnPath] at hm
  | T c a y vy b iha ihb =>
    simp only [isBST, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨ha_lt, hb_gt⟩, hba⟩, hbb⟩ := hb
    obtain ⟨hca, hcb, _⟩ := (noRedRed_T_iff c a y vy b).mp hc
    simp only [hasBadRLOnPath, Bool.or_eq_true] at hm
    rcases hm with hbad | hrec
    · -- A bad RL node right here at the root.
      cases c with
      | R => simp [isBadRLNode] at hbad
      | B =>
        cases b with
        | E => simp [isBadRLNode] at hbad
        | T cb l0 z vz r0 =>
          cases cb with
          | B => simp [isBadRLNode] at hbad
          | R =>
            simp only [isBadRLNode, Bool.and_eq_true, decide_eq_true_eq] at hbad
            obtain ⟨⟨⟨hyk, hkz⟩, hne⟩, halt⟩ := hbad
            obtain ⟨hbl0, _, hcl0, _⟩ := (noRedRed_T_R l0 z vz r0).mp hcb
            simp only [isBST, Bool.and_eq_true] at hbb
            obtain ⟨⟨_, hbl0_bst⟩, _⟩ := hbb
            simp only [every, Bool.and_eq_true] at hb_gt
            obtain ⟨⟨_, hl0_gt⟩, _⟩ := hb_gt
            cases l0 with
            | E => simp [nonEmpty] at hne
            | T cl0 l1 lk lv l2 =>
              cases cl0 with
              | R => simp [blackRoot] at hbl0
              | B =>
                have hred : redb (Sb_swap_bc.ins k v (T B l1 lk lv l2)) = true := by
                  have h1 := (alternatingPath_sb k v hcl0).1
                  rw [halt] at h1
                  simpa [blackRoot] using h1.symm
                obtain ⟨B1, y1, w1, c1, z1, u1, d1, hins, hy1z1⟩ :=
                  ins_sb_B_red_shape k v hbl0_bst hcl0 hred
                have hgt_all :
                    every (fun q => decide (y < q)) (Sb_swap_bc.ins k v (T B l1 lk lv l2)) = true :=
                  every_ins_sb (by simp [hyk]) hl0_gt
                rw [hins] at hgt_all
                simp only [every, Bool.and_eq_true, decide_eq_true_eq] at hgt_all
                have hyy1 : y < y1 := hgt_all.1.1
                have hnotlt : ¬ k < y := by omega
                have hstep1 :
                    Sb_swap_bc.ins k v (T B a y vy (T R (T B l1 lk lv l2) z vz r0)) =
                      Sb_swap_bc.balance B a y vy
                        (Sb_swap_bc.ins k v (T R (T B l1 lk lv l2) z vz r0)) := by
                  rw [Sb_swap_bc.ins]
                  simp only [hnotlt, hyk, ite_false, ite_true]
                have hstep2 :
                    Sb_swap_bc.ins k v (T R (T B l1 lk lv l2) z vz r0) =
                      T R (Sb_swap_bc.ins k v (T B l1 lk lv l2)) z vz r0 := by
                  rw [Sb_swap_bc.ins]
                  simp only [hkz, ite_true, balance_sb_R]
                rw [hstep1, hstep2, hins, balance_sb_arm3 (rrb_of_noRedRed hca)]
                left
                refine ⟨?_, ?_⟩
                · simp [every, show ¬ z1 < y1 by omega]
                · simp [every, show ¬ y1 < y by omega]
    · -- A bad RL node strictly below the root.
      simp only [Sb_swap_bc.ins]
      split at hrec
      · next hlt =>
        simp only [hlt, ite_true]
        have hinv := iha hba hca hrec
        cases c with
        | R => exact Or.inr (Or.inr (Or.inl hinv))
        | B => exact bal_inv_l (ins_sb_RRsep k v hba) hinv
      · next hlt =>
        simp only [hlt, ite_false]
        split at hrec
        · next hgt =>
          simp only [hgt, ite_true]
          have hinv := ihb hbb hcb hrec
          cases c with
          | R => exact Or.inr (Or.inr (Or.inr hinv))
          | B => exact bal_inv_r (ins_sb_RRsep k v hbb) hinv
        · simp at hrec

/-- On a valid input in b, `Sb_swap_bc.insert` breaks the BST invariant. -/
theorem isBST_sb_insert_false (x : Input) (hv : Valid x) (hm : member x = true) :
    isBST (Sb_swap_bc.insert x.k x.v x.t) = false := by
  obtain ⟨hb, _, hc⟩ := (isRBT_iff x.t).mp hv
  exact Inv_not_isBST (Inv_blacken_sb (ins_sb_bad x.k x.v hb hc hm))

/-- **Bug soundness (PROVED).** On a valid input in b, `prop_InsertValid` returns `some false`,
so `P x` fails. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  rintro ⟨hvalid, _, _⟩
  have hfalse : SpecSb_swap_bc.prop_InsertValid x.t x.k x.v = some false := by
    have hv' : isRBT x.t = true := hv
    simp only [SpecSb_swap_bc.prop_InsertValid, implies, hv', ite_true]
    simp only [isRBT, isBST_sb_insert_false x hv hm, Bool.false_and]
  exact hvalid hfalse

/-! ## Fix correctness (`FC`) and exact footprint -/

/-- **Fix correctness (PROVED).** On every valid input (in particular in b), the correct insert
satisfies all three components of `P`. -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true) : Pf x :=
  ⟨by simp [Holds, SpecSf.prop_InsertValid_valid hv x.k x.v],
   fun k2 => by simp [Holds, SpecSf.prop_InsertPost_valid hv x.k k2 x.v],
   by simp [Holds, SpecSf.prop_InsertModel_valid hv x.k x.v]⟩

/-- **Exact footprint.** On a valid input in b, the buggy and correct inserts differ (the buggy
result fails `isBST`, while the correct result satisfies `isBST`). Together with `fix_soundness`,
`¬ member` is the exact set of valid inputs on which the fix leaves the output unchanged. -/
theorem footprint_exact (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_swap_bc.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t := by
  intro heq
  have h1 : isBST (Sb_swap_bc.insert x.k x.v x.t) = false := isBST_sb_insert_false x hv hm
  have h2 : isBST (Sf.insert x.k x.v x.t) = true :=
    ((isRBT_iff _).mp (Sf.isRBT_insert x.k x.v hv)).1
  rw [heq] at h1
  exact Bool.false_ne_true (h1.symm.trans h2)

end RBT.Claims.swap_bc
