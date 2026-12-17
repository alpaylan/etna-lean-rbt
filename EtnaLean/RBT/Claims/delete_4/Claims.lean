import EtnaLean.RBT.Claims.delete_4.Pred
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/delete_4: bug soundness, fix correctness, and fix soundness

S = `delete x.k x.t`. The mutant `Sb_delete_4.del` handles `x < y` and `y < x` by recursing
directly into `a` or `b` (`del x a f'` / `del x b f'`) instead of calling `delLeft` / `delRight`,
discarding the root `(y, vy)` and the sibling subtree whenever `x.t` is non-empty and `x.k ≠ y`.
b = `member`: `x.t` is non-empty and `x.k` differs from its root key.

- **BS**: PROVED unconditionally (no fuel bound, no `Sf` correctness theorems).
- **FC**: RESTRICTED to `2 * Sf.size x.t < fuel` (the `RBT.Lib.Sf` fuel bound), and REFUTED
  without a fuel bound via a symbolic height-50000 complete black tree where `Sf.del` exhausts
  `fuel = 100000`.
- **FS**: PROVED unconditionally (no `Valid`, no fuel bound, no `Sf` correctness theorems).
- **Exact footprint (extra)**: under `2 * Sf.size x.t < fuel`, `Valid x → member x = true →
  Sb ≠ Sf`, so `r = ¬b` is an exact, pure-input footprint within the fuel bound.
-/

namespace RBT.Claims.delete_4
open RBT Color Tree RBT.SpecLib Etna

/-! ## Bug soundness -/

theorem every_sb_blacken (p : Int → Bool) (t : Tree) :
    every p (Sb_delete_4.blacken t) = every p t := by
  cases t <;> rfl

theorem every_sb_redden {p : Int → Bool} {t t' : Tree}
    (h : Sb_delete_4.redden t = some t') (hp : every p t = true) : every p t' = true := by
  cases t with
  | E => simp [Sb_delete_4.redden] at h
  | T c l k v r =>
    cases c with
    | R => simp [Sb_delete_4.redden] at h
    | B =>
      simp only [Sb_delete_4.redden, Option.some.injEq] at h
      subst h
      exact hp

theorem every_sb_balance {p : Int → Bool} (c : Color) {l : Tree} {k v : Int} {r : Tree}
    (hk : p k = true) (hl : every p l = true) (hr : every p r = true) :
    every p (Sb_delete_4.balance c l k v r) = true := by
  unfold Sb_delete_4.balance
  split <;> simp only [every, Bool.and_eq_true] at hk hl hr ⊢ <;> grind

theorem every_sb_balLeft {p : Int → Bool} {l : Tree} {k v : Int} {r t' : Tree}
    (h : Sb_delete_4.balLeft l k v r = some t')
    (hk : p k = true) (hl : every p l = true) (hr : every p r = true) :
    every p t' = true := by
  unfold Sb_delete_4.balLeft at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [every, Bool.and_eq_true] at hk hl hr ⊢
    grind
  · simp only [Option.some.injEq] at h
    subst h
    apply every_sb_balance B hk hl
    simp only [every, Bool.and_eq_true] at hr ⊢
    grind
  · simp only [Bind.bind, Option.bind] at h
    split at h
    · simp at h
    · next c' hred =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [every, Bool.and_eq_true] at hr
      have hc' : every p c' = true := every_sb_redden hred hr.2
      simp only [every, Bool.and_eq_true]
      exact ⟨⟨hr.1.2.1.1, ⟨⟨hk, hl⟩, hr.1.2.1.2⟩⟩, every_sb_balance B hr.1.1 hr.1.2.2 hc'⟩
  · simp at h

theorem every_sb__join (p : Int → Bool) (f : Nat) :
    ∀ {a b t' : Tree}, Sb_delete_4._join a b f = some t' →
      every p a = true → every p b = true → every p t' = true := by
  induction f with
  | zero =>
    intro a b t' h _ _
    simp [Sb_delete_4._join] at h
  | succ f ih =>
    intro a b t' h ha hb
    cases a with
    | E =>
      simp only [Sb_delete_4._join, Option.some.injEq] at h
      subst h
      exact hb
    | T ca a1 ak av a2 =>
      cases b with
      | E =>
        cases ca <;> simp only [Sb_delete_4._join, Option.some.injEq] at h <;> subst h <;> exact ha
      | T cb b1 bk bv b2 =>
        simp only [every, Bool.and_eq_true] at ha hb
        cases ca <;> cases cb
        · -- R, R
          simp only [Sb_delete_4._join] at h
          cases hj : Sb_delete_4._join a2 b1 f with
          | none => simp [hj] at h
          | some bc =>
            have hbc := ih hj ha.2 hb.1.2
            simp only [hj] at h
            cases bc with
            | E =>
              simp only [Option.some.injEq] at h; subst h
              simp only [every, Bool.and_eq_true] at hbc ⊢; grind
            | T cbc b' z vz c' =>
              cases cbc with
              | R =>
                simp only [Option.some.injEq] at h; subst h
                simp only [every, Bool.and_eq_true] at hbc ⊢; grind
              | B =>
                simp only [Option.some.injEq] at h; subst h
                simp only [every, Bool.and_eq_true] at hbc ⊢; grind
        · -- R, B
          simp only [Sb_delete_4._join, Bind.bind, Option.bind] at h
          cases hj : Sb_delete_4._join a2 (T B b1 bk bv b2) f with
          | none => simp [hj] at h
          | some u =>
            simp only [hj, Option.some.injEq] at h; subst h
            have hu := ih hj ha.2 (by simp [every, hb])
            simp only [every, Bool.and_eq_true]; grind
        · -- B, R
          simp only [Sb_delete_4._join, Bind.bind, Option.bind] at h
          cases hj : Sb_delete_4._join (T B a1 ak av a2) b1 f with
          | none => simp [hj] at h
          | some u =>
            simp only [hj, Option.some.injEq] at h; subst h
            have hu := ih hj (by simp [every, ha]) hb.1.2
            simp only [every, Bool.and_eq_true]; grind
        · -- B, B
          simp only [Sb_delete_4._join] at h
          cases hj : Sb_delete_4._join a2 b1 f with
          | none => simp [hj] at h
          | some bc =>
            have hbc := ih hj ha.2 hb.1.2
            simp only [hj] at h
            cases bc with
            | E =>
              exact every_sb_balLeft h ha.1.1 ha.1.2
                (by simp only [every, Bool.and_eq_true]; exact ⟨⟨hb.1.1, trivial⟩, hb.2⟩)
            | T cbc b' z vz c' =>
              cases cbc with
              | R =>
                simp only [Option.some.injEq] at h; subst h
                simp only [every, Bool.and_eq_true] at hbc ⊢; grind
              | B =>
                exact every_sb_balLeft h ha.1.1 ha.1.2
                  (by simp only [every, Bool.and_eq_true] at hbc ⊢; exact ⟨⟨hb.1.1, hbc⟩, hb.2⟩)

theorem every_sb_del (p : Int → Bool) (x : Int) (f : Nat) :
    ∀ {t t' : Tree}, Sb_delete_4.del x t f = some t' →
      every p t = true → every p t' = true := by
  induction f with
  | zero =>
    intro t t' h _
    simp [Sb_delete_4.del] at h
  | succ f ih =>
    intro t t' h ht
    cases t with
    | E =>
      simp only [Sb_delete_4.del, Option.some.injEq] at h
      subst h
      exact ht
    | T c a y vy b =>
      simp only [every, Bool.and_eq_true] at ht
      simp only [Sb_delete_4.del] at h
      split at h
      · exact ih h ht.1.2
      · split at h
        · exact ih h ht.2
        · exact every_sb__join p fuel h ht.1.2 ht.2

theorem sb_find_eq_none_of_every {p : Int → Bool} {k : Int} {t : Tree}
    (hp : every p t = true) (hk : p k = false) : Sb_delete_4.find k t = none := by
  induction t with
  | E => rfl
  | T c l y vy r ihl ihr =>
    simp only [every, Bool.and_eq_true] at hp
    simp only [Sb_delete_4.find]
    split
    · exact ihl hp.1.2
    · split
      · exact ihr hp.2
      · exfalso
        have hky : k = y := by omega
        rw [hky, hp.1.1] at hk
        simp at hk

/-- When `x.t` is a valid RBT with root key `y ≠ x.k`, `prop_DeletePost` fails at `k2 = y`:
the buggy `delete` either returns `none` or returns a tree whose keys all lie strictly on one
side of `y`, so `find y` is `none` instead of `some vy`. -/
theorem sb_prop_DeletePost_fails {x : Input} (hv : Valid x) (hm : member x = true) :
    ∃ k2, SpecSb_delete_4.prop_DeletePost x.t x.k k2 = some false := by
  rcases x with ⟨t, k⟩
  cases t with
  | E => simp [member, rootKeyDiffers] at hm
  | T c a y vy b =>
    have hne : k ≠ y := by
      simpa [member, rootKeyDiffers] using hm
    have hbst : isBST (T c a y vy b) = true := ((isRBT_iff _).mp hv).1
    simp only [isBST, Bool.and_eq_true] at hbst
    refine ⟨y, ?_⟩
    simp only [SpecSb_delete_4.prop_DeletePost, implies, show isRBT (T c a y vy b) = true from hv,
      ite_true]
    cases hd : Sb_delete_4.delete k (T c a y vy b) with
    | none => rfl
    | some t' =>
      simp only [Sb_delete_4.delete, Bind.bind, Option.bind] at hd
      cases hdel : Sb_delete_4.del k (T c a y vy b) fuel with
      | none => simp [hdel] at hd
      | some t0 =>
        simp only [hdel, Option.some.injEq] at hd
        subst hd
        have hfuel : fuel = 99999 + 1 := rfl
        rw [hfuel] at hdel
        simp only [Sb_delete_4.del] at hdel
        have hfind_none : Sb_delete_4.find y (Sb_delete_4.blacken t0) = none := by
          by_cases hlt : k < y
          · simp only [hlt, ite_true] at hdel
            have hev := every_sb_del (fun z => decide (z < y)) k 99999 hdel hbst.1.1.1
            rw [← every_sb_blacken] at hev
            exact sb_find_eq_none_of_every hev (by simp)
          · have hgt : y < k := by omega
            simp only [hlt, hgt, ite_false, ite_true] at hdel
            have hev := every_sb_del (fun z => decide (y < z)) k 99999 hdel hbst.1.1.2
            rw [← every_sb_blacken] at hev
            exact sb_find_eq_none_of_every hev (by simp)
        have hfind_orig : Sb_delete_4.find y (T c a y vy b) = some vy := by
          simp [Sb_delete_4.find]
        simp [hfind_none, hfind_orig, hne, eqb]

/-- **BS**: on a valid RBT whose root key differs from `x.k`, P fails on the buggy code
(unconditionally, with no fuel bound). -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  intro ⟨hpost, _⟩
  obtain ⟨k2, hfail⟩ := sb_prop_DeletePost_fails hv hm
  exact hpost k2 hfail

/-! ## Fix correctness (restricted to the fuel bound, and refuted without it) -/

/-- **FC (RESTRICTED)**: under the `RBT.Lib.Sf` fuel bound `2 * Sf.size x.t < fuel`, P holds on
the correct code at every valid input (`member` is not used). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true)
    (hf : 2 * Sf.size x.t < fuel) : Pf x :=
  ⟨fun k2 => by simp [Holds, SpecSf.prop_DeletePost_valid hv hf],
   by simp [Holds, SpecSf.prop_DeleteModel_valid hv hf]⟩

/-- Complete all-black binary tree of height `n` holding keys `lo, lo + 1, ..., lo + 2^n - 2`. -/
def fullBlack (lo : Int) : Nat → Tree
  | 0 => E
  | n + 1 =>
    let half : Int := (2 ^ n : Nat)
    T B (fullBlack lo n) (lo + half - 1) 0 (fullBlack (lo + half) n)

theorem every_mono {p q : Int → Bool} {t : Tree} (h : ∀ z, p z = true → q z = true)
    (hp : every p t = true) : every q t = true := by
  induction t with
  | E => rfl
  | T c l k v r ihl ihr =>
    simp only [every, Bool.and_eq_true] at hp ⊢
    exact ⟨⟨h k hp.1.1, ihl hp.1.2⟩, ihr hp.2⟩

theorem two_pow_int_pos (n : Nat) : (0 : Int) < ((2 ^ n : Nat) : Int) := by
  exact_mod_cast Nat.two_pow_pos n

theorem two_pow_int_succ (n : Nat) :
    ((2 ^ (n + 1) : Nat) : Int) = ((2 ^ n : Nat) : Int) + ((2 ^ n : Nat) : Int) := by
  have h : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  exact_mod_cast h

theorem every_fullBlack (lo : Int) (n : Nat) :
    every (fun z => decide (lo ≤ z ∧ z < lo + ((2 ^ n : Nat) : Int) - 1)) (fullBlack lo n) = true := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [fullBlack, every, Bool.and_eq_true]
    have hpow := two_pow_int_succ n
    have hpos := two_pow_int_pos n
    refine ⟨⟨by simp only [decide_eq_true_eq]; omega, ?_⟩, ?_⟩
    · exact every_mono (fun z hz => by simp only [decide_eq_true_eq] at hz ⊢; omega) (ih lo)
    · exact every_mono (fun z hz => by simp only [decide_eq_true_eq] at hz ⊢; omega)
        (ih (lo + ((2 ^ n : Nat) : Int)))

theorem isBST_fullBlack (lo : Int) (n : Nat) : isBST (fullBlack lo n) = true := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [fullBlack, isBST, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ih lo⟩, ih (lo + ((2 ^ n : Nat) : Int))⟩
    · exact every_mono (fun z hz => by simp only [decide_eq_true_eq] at hz ⊢; omega)
        (every_fullBlack lo n)
    · exact every_mono (fun z hz => by simp only [decide_eq_true_eq] at hz ⊢; omega)
        (every_fullBlack (lo + ((2 ^ n : Nat) : Int)) n)

theorem blackHeightGo_fullBlack (lo : Int) (n : Nat) :
    blackHeightGo (fullBlack lo n) = (true, (n : Int) + 1) := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [fullBlack, blackHeightGo, ih, isBlack]
    simp

theorem noRedRed_fullBlack (lo : Int) (n : Nat) : noRedRed (fullBlack lo n) = true := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => simp [fullBlack, noRedRed, ih]

theorem isRBT_fullBlack (lo : Int) (n : Nat) : isRBT (fullBlack lo n) = true := by
  simp [isRBT, isBST_fullBlack, consistentBlackHeight, blackHeightGo_fullBlack, noRedRed_fullBlack]

/-- Searching for `lo - 1` walks down the left spine of `fullBlack lo n`, consuming 2 units of
fuel per level (`del` → `delLeft` → `del`), so `2 * n` units of fuel are exhausted. -/
theorem sf_del_fullBlack_none (lo : Int) (n : Nat) :
    Sf.del (lo - 1) (fullBlack lo n) (2 * n) = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hstep]
    have hpos : 0 < (2 ^ n : Nat) := Nat.two_pow_pos n
    have hlt : lo - 1 < lo + ((2 ^ n : Nat) : Int) - 1 := by omega
    simp only [fullBlack, Sf.del, hlt, ite_true]
    cases n with
    | zero => rfl
    | succ m =>
      simp only [fullBlack, Sf.delLeft, Bind.bind, Option.bind]
      change Option.bind (Sf.del (lo - 1) (fullBlack lo (m + 1)) (2 * (m + 1))) _ = none
      rw [ih]
      rfl

theorem member_fullBlack_succ (lo : Int) (n : Nat) :
    member ⟨fullBlack lo (n + 1), lo - 1⟩ = true := by
  have hpos := two_pow_int_pos n
  have hne : lo - 1 ≠ lo + ((2 ^ n : Nat) : Int) - 1 := by omega
  simp only [fullBlack, member, rootKeyDiffers, bne_iff_ne, ne_eq]
  exact hne

theorem fix_correctness_refuted_at (n : Nat) (hfuel : fuel = 2 * (n + 1)) :
    Valid ⟨fullBlack 0 (n + 1), -1⟩ ∧
      member ⟨fullBlack 0 (n + 1), -1⟩ = true ∧
      ¬ Pf ⟨fullBlack 0 (n + 1), -1⟩ := by
  refine ⟨isRBT_fullBlack 0 (n + 1), ?_, ?_⟩
  · have h1 : (-1 : Int) = 0 - 1 := rfl
    rw [h1]
    exact member_fullBlack_succ 0 n
  · intro ⟨_, hmodel⟩
    have hdel : Sf.del (-1) (fullBlack 0 (n + 1)) fuel = none := by
      have h1 : (-1 : Int) = 0 - 1 := rfl
      rw [hfuel, h1]
      exact sf_del_fullBlack_none 0 (n + 1)
    have hdelete : Sf.delete (-1) (fullBlack 0 (n + 1)) = none := by
      simp only [Sf.delete, Bind.bind, Option.bind, hdel]
    have hv : isRBT (fullBlack 0 (n + 1)) = true := isRBT_fullBlack 0 (n + 1)
    exact hmodel (by simp only [SpecSf.prop_DeleteModel, implies, hv, hdelete, ite_true])

/-- Symbolic witness refuting unrestricted FC: a valid height-50000 all-black RBT with `k = -1`. -/
def fcWitness : Input := ⟨fullBlack 0 (49999 + 1), -1⟩

/-- **FC without fuel bound is REFUTED**: `fcWitness` is a valid member where `Sf.delete` exhausts
`fuel = 100000` and returns `none`, falsifying `prop_DeleteModel` (hence `Pf`). -/
theorem fix_correctness_refuted_without_fuel :
    Valid fcWitness ∧ member fcWitness = true ∧ ¬ Pf fcWitness :=
  fix_correctness_refuted_at 49999 rfl

/-! ## Fix soundness -/

theorem sb_blacken_eq_sf_blacken (t : Tree) : Sb_delete_4.blacken t = Sf.blacken t := by
  cases t <;> rfl

theorem sb_redden_eq_sf_redden (t : Tree) : Sb_delete_4.redden t = Sf.redden t := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> rfl

theorem sb_balance_eq_sf_balance (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    Sb_delete_4.balance c l k v r = Sf.balance c l k v r := by
  unfold Sb_delete_4.balance Sf.balance
  split <;> split <;> first | rfl | grind

theorem sb_balLeft_eq_sf_balLeft (l : Tree) (k v : Int) (r : Tree) :
    Sb_delete_4.balLeft l k v r = Sf.balLeft l k v r := by
  unfold Sb_delete_4.balLeft Sf.balLeft
  split <;> split <;> simp_all [sb_balance_eq_sf_balance, sb_redden_eq_sf_redden] <;> grind

theorem sb__join_eq_sf__join (f : Nat) :
    ∀ a b : Tree, Sb_delete_4._join a b f = Sf._join a b f := by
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
        · simp only [Sb_delete_4._join, Sf._join, ih]
          cases Sf._join a2 b1 f with
          | none => rfl
          | some bc =>
            cases bc with
            | E => rfl
            | T cbc _ _ _ _ => cases cbc <;> rfl
        · simp only [Sb_delete_4._join, Sf._join, Bind.bind, Option.bind, ih]
        · simp only [Sb_delete_4._join, Sf._join, Bind.bind, Option.bind, ih]
        · simp only [Sb_delete_4._join, Sf._join, ih]
          cases Sf._join a2 b1 f with
          | none => rfl
          | some bc =>
            cases bc with
            | E => exact sb_balLeft_eq_sf_balLeft ..
            | T cbc _ _ _ _ =>
              cases cbc with
              | R => rfl
              | B => exact sb_balLeft_eq_sf_balLeft ..

theorem sb_join_eq_sf_join (a b : Tree) : Sb_delete_4.join a b = Sf.join a b :=
  sb__join_eq_sf__join fuel a b

/-- **FS**: off b (`x.t = E` or `x.k` is the root key of `x.t`), the buggy and correct `delete`
produce the exact same output (no validity or fuel bound needed). -/
theorem fix_soundness (x : Input) (_hv : Valid x) (hm : member x = false) :
    Sb_delete_4.delete x.k x.t = Sf.delete x.k x.t := by
  rcases x with ⟨t, k⟩
  cases t with
  | E =>
    have hfuel : fuel = 99999 + 1 := rfl
    simp [Sb_delete_4.delete, Sf.delete, hfuel, Sb_delete_4.del, Sf.del,
      Sb_delete_4.blacken, Sf.blacken]
  | T c a y vy b =>
    have hky : k = y := by
      simpa [member, rootKeyDiffers] using hm
    subst hky
    have hfuel : fuel = 99999 + 1 := rfl
    simp only [Sb_delete_4.delete, Sf.delete, hfuel, Sb_delete_4.del, Sf.del,
      Int.lt_irrefl, ite_false, sb_join_eq_sf_join, Bind.bind, Option.bind]
    cases Sf.join a b with
    | none => rfl
    | some t' => simp [sb_blacken_eq_sf_blacken]

/-! ## Extra: exact footprint under the fuel bound -/

theorem sb_find_eq_sf_find (k : Int) (t : Tree) : Sb_delete_4.find k t = Sf.find k t := by
  induction t with
  | E => rfl
  | T c l y vy r ihl ihr =>
    simp only [Sb_delete_4.find, Sf.find]
    split
    · exact ihl
    · split
      · exact ihr
      · rfl

/-- On every valid RBT within the fuel bound where b holds, the buggy and correct outputs differ
(so `r = ¬b` is an exact, pure-input footprint under `2 * Sf.size x.t < fuel`). -/
theorem fix_changes_output (x : Input) (hv : Valid x) (hm : member x = true)
    (hf : 2 * Sf.size x.t < fuel) :
    Sb_delete_4.delete x.k x.t ≠ Sf.delete x.k x.t := by
  intro heq
  obtain ⟨k2, hb⟩ := sb_prop_DeletePost_fails hv hm
  have hsf := SpecSf.prop_DeletePost_valid hv hf x.k k2
  simp only [SpecSb_delete_4.prop_DeletePost, SpecSf.prop_DeletePost, heq,
    sb_find_eq_sf_find] at hb hsf
  cases hd : Sf.delete x.k x.t with
  | none => simp [hd] at hb hsf; rw [hb] at hsf; simp at hsf
  | some t' => simp [hd] at hb hsf; rw [hb] at hsf; simp at hsf

end RBT.Claims.delete_4
