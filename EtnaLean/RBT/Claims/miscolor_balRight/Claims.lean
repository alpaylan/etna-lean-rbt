import EtnaLean.RBT.Claims.miscolor_balRight.Pred
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/miscolor_balRight: bug soundness, fix correctness and fix soundness

S = `delete x.k x.t`. The mutant `Sb_miscolor_balRight.balRight` omits `redden a` in its third
branch (`T R a x vx (T B b y vy c), z, vz, bl`), leaving `a` black and producing a node
`T B a x vx b` whose children have black heights `bh b + 1` and `bh b`.

b = `member` (`hitsRedLeftSibling`): the search path for `k` turns right past a red left child
(whose right child is black) into a black right subtree satisfying `blackDeficitPath`.

Results:
- **BS** (`bug_soundness`): **PROVED** unconditionally (no fuel bound; fuel exhaustion also fails
  `prop_DeleteValid`). Does not use `RBT.Lib.Sf` correctness theorems.
- **FC** (`fix_correctness`): **RESTRICTED** to `2 * Sf.size x.t < fuel` (from
  `SpecSf.prop_DeleteValid_valid`); **REFUTED** without a fuel bound
  (`fix_correctness_refuted_without_fuel`, symbolic complete-black witness of height `fuel / 2 + 1`).
- **FS** (`fix_soundness`): **PROVED** unconditionally (no fuel bound). Does not use `RBT.Lib.Sf`
  correctness theorems.
- Exact footprint under fuel (`fix_changes_output`): under `2 * Sf.size x.t < fuel`,
  `Valid x → member x = true → Sb x ≠ Sf x`, so `¬ member` is an exact footprint within the fuel
  bound (without it, `fcWitness` has `member = true` and `Sb = Sf = none`).
-/

namespace RBT.Claims.miscolor_balRight
open RBT Color Tree RBT.SpecLib Etna

/-! ## Shared bridge between `Sb_miscolor_balRight` and `Sf` -/

private theorem sb_blacken_eq (t : Tree) :
    Sb_miscolor_balRight.blacken t = Sf.blacken t := by
  cases t <;> rfl

private theorem sb_redden_eq (t : Tree) :
    Sb_miscolor_balRight.redden t = Sf.redden t := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> rfl

private theorem sb_balance_eq (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    Sb_miscolor_balRight.balance c l k v r = Sf.balance c l k v r := by
  unfold Sb_miscolor_balRight.balance Sf.balance
  split <;> first | rfl | (split <;> grind)

private theorem sb_balLeft_eq (l : Tree) (k v : Int) (r : Tree) :
    Sb_miscolor_balRight.balLeft l k v r = Sf.balLeft l k v r := by
  unfold Sb_miscolor_balRight.balLeft Sf.balLeft
  split <;> first | rfl | (split <;> simp_all [sb_balance_eq, sb_redden_eq] <;> grind)

private theorem sb_join__eq (f : Nat) :
    ∀ a b, Sb_miscolor_balRight._join a b f = Sf._join a b f := by
  induction f with
  | zero => intro a b; rfl
  | succ f ih =>
    intro a b
    cases a with
    | E => rfl
    | T ca a1 ak av a2 =>
      cases b with
      | E => cases ca <;> rfl
      | T cb b1 bk bv b2 =>
        cases ca <;> cases cb
        · simp only [Sb_miscolor_balRight._join, Sf._join, ih]; rfl
        · simp only [Sb_miscolor_balRight._join, Sf._join, ih]
        · simp only [Sb_miscolor_balRight._join, Sf._join, ih]
        · simp only [Sb_miscolor_balRight._join, Sf._join, ih]
          cases Sf._join a2 b1 f with
          | none => rfl
          | some bc =>
            cases bc with
            | E => exact sb_balLeft_eq ..
            | T cbc _ _ _ _ =>
              cases cbc with
              | R => rfl
              | B => exact sb_balLeft_eq ..

private theorem sb_join_eq (a b : Tree) :
    Sb_miscolor_balRight.join a b = Sf.join a b :=
  sb_join__eq fuel a b

private theorem sb_balRight_eq_of {l : Tree} {k v : Int} {r : Tree}
    (h : blackRoot r = false ∨ isRedWithBlackRight l = false) :
    Sb_miscolor_balRight.balRight l k v r = Sf.balRight l k v r := by
  unfold Sb_miscolor_balRight.balRight Sf.balRight
  split
  · rfl
  · split <;> simp_all [sb_balance_eq] <;> grind
  · simp only [blackRoot, isRedWithBlackRight] at h
    rcases h with h | h
    · next hnotr =>
      cases r with
      | E => simp at h
      | T c _ _ _ _ => cases c with | B => simp at h | R => exact False.elim (hnotr _ _ _ _ rfl)
    · simp at h
  · split <;> grind

/-! ## Root color of `Sf._join` and `Sf.del` vs `blackDeficitPath` -/

private theorem blackRoot_balance_B_TR_right {l : Tree} {k v : Int}
    (hl : blackRoot l = true) (b1 : Tree) (bk bv : Int) (b2 : Tree) :
    blackRoot (Sf.balance B l k v (T R b1 bk bv b2)) = (blackRoot b1 && blackRoot b2) := by
  unfold Sf.balance
  split
  · simp [blackRoot] at hl
  · simp [blackRoot] at hl
  · simp_all [blackRoot]
  · simp_all [blackRoot]
  · next h3 h4 =>
    have hb1 : blackRoot b1 = true := by
      cases b1 with
      | E => rfl
      | T c _ _ _ _ => cases c with | B => rfl | R => exact absurd rfl (h3 _ _ _ _ _ _ _ rfl)
    have hb2 : blackRoot b2 = true := by
      cases b2 with
      | E => rfl
      | T c _ _ _ _ => cases c with | B => rfl | R => exact absurd rfl (h4 _ _ _ _ _ _ _ rfl)
    rw [hb1, hb2]; rfl

private theorem blackRoot_balance_B_TR_left (a1 : Tree) (ak av : Int) (a2 : Tree)
    {k v : Int} {r : Tree} (hr : blackRoot r = true) :
    blackRoot (Sf.balance B (T R a1 ak av a2) k v r) = (blackRoot a1 && blackRoot a2) := by
  unfold Sf.balance
  split
  · simp_all [blackRoot]
  · simp_all [blackRoot]
  · simp [blackRoot] at hr
  · simp [blackRoot] at hr
  · next h1 h2 =>
    have ha1 : blackRoot a1 = true := by
      cases a1 with
      | E => rfl
      | T c _ _ _ _ => cases c with | B => rfl | R => exact absurd rfl (h1 _ _ _ _ _ _ _ rfl)
    have ha2 : blackRoot a2 = true := by
      cases a2 with
      | E => rfl
      | T c _ _ _ _ => cases c with | B => rfl | R => exact absurd rfl (h2 _ _ _ _ _ _ _ rfl)
    rw [ha1, ha2]; rfl

private theorem blackRoot_balLeft_of_blackRoot {l : Tree} {k v : Int} {r o : Tree}
    (hl : blackRoot l = true) (hr : r ≠ E) (h : Sf.balLeft l k v r = some o) :
    blackRoot o = allBlackNode r := by
  unfold Sf.balLeft at h
  split at h
  · simp [blackRoot] at hl
  · simp only [Option.some.injEq] at h; subst h
    exact blackRoot_balance_B_TR_right hl ..
  · simp only [Bind.bind, Option.bind] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; rfl
  · simp at h

private theorem blackRoot_balRight_of_blackRoot {l : Tree} {k v : Int} {r o : Tree}
    (hr : blackRoot r = true) (hl : l ≠ E) (h : Sf.balRight l k v r = some o) :
    blackRoot o = allBlackNode l := by
  unfold Sf.balRight at h
  split at h
  · simp [blackRoot] at hr
  · simp only [Option.some.injEq] at h; subst h
    exact blackRoot_balance_B_TR_left _ _ _ _ hr
  · simp only [Bind.bind, Option.bind] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; rfl
  · simp at h

private theorem blackRoot_balLeft_of_red {l : Tree} {k v : Int} {r o : Tree}
    (hl : blackRoot l = false) (h : Sf.balLeft l k v r = some o) :
    blackRoot o = false := by
  cases l with
  | E => simp [blackRoot] at hl
  | T cl _ _ _ _ =>
    cases cl with
    | B => simp [blackRoot] at hl
    | R => simp only [Sf.balLeft, Option.some.injEq] at h; subst h; rfl

private theorem blackRoot_balRight_of_red {l : Tree} {k v : Int} {r o : Tree}
    (hr : blackRoot r = false) (h : Sf.balRight l k v r = some o) :
    blackRoot o = false := by
  cases r with
  | E => simp [blackRoot] at hr
  | T cr _ _ _ _ =>
    cases cr with
    | B => simp [blackRoot] at hr
    | R =>
      unfold Sf.balRight at h
      simp only [Option.some.injEq] at h; subst h; rfl

/-- On equal-black-height trees with consistent black heights, `Sf._join` returns a
black-or-empty root iff `a` has a `blackRightSpine` and `b` has a `blackLeftSpine`. -/
private theorem blackRoot_join_iff (f : Nat) :
    ∀ {a b j : Tree},
      consistentBlackHeight a = true → consistentBlackHeight b = true → bh a = bh b →
      Sf._join a b f = some j →
      (blackRoot j = true ↔ blackRightSpine a = true ∧ blackLeftSpine b = true) := by
  induction f with
  | zero => intro a b j _ _ _ h; simp [Sf._join] at h
  | succ f ih =>
    intro a b j ha hb hab h
    cases a with
    | E =>
      simp only [Sf._join, Option.some.injEq] at h; subst h
      cases b with
      | E => simp [blackRoot, blackRightSpine, blackLeftSpine]
      | T cb b1 _ _ _ =>
        cases cb with
        | R => simp [blackRoot, blackLeftSpine]
        | B => simp [bh] at hab
    | T ca a1 ak av a2 =>
      cases b with
      | E =>
        cases ca with
        | R => simp only [Sf._join, Option.some.injEq] at h; subst h; simp [blackRoot, blackRightSpine]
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
            | E => simp only [Option.some.injEq] at h; subst h; simp [blackRoot, blackRightSpine]
            | T cbc _ _ _ _ =>
              cases cbc <;>
                (simp only [Option.some.injEq] at h; subst h; simp [blackRoot, blackRightSpine])
        · -- R, B
          simp only [Sf._join, Bind.bind, Option.bind] at h
          cases hj : Sf._join a2 (T B b1 bk bv b2) f with
          | none => simp [hj] at h
          | some t' =>
            simp only [hj, Option.some.injEq] at h; subst h; simp [blackRoot, blackRightSpine]
        · -- B, R
          simp only [Sf._join, Bind.bind, Option.bind] at h
          cases hj : Sf._join (T B a1 ak av a2) b1 f with
          | none => simp [hj] at h
          | some t' =>
            simp only [hj, Option.some.injEq] at h; subst h; simp [blackRoot, blackLeftSpine]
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
              cases hba1 : blackRoot a1 with
              | false =>
                have hr := blackRoot_balLeft_of_red hba1 h
                simp [hr, blackRightSpine, hba1]
              | true =>
                have hr := blackRoot_balLeft_of_blackRoot hba1 (by simp) h
                have hsp := hbc.mp rfl
                rw [hr]
                simp only [allBlackNode, blackRightSpine, blackLeftSpine, hba1, hsp,
                  Bool.and_true]
                simp [blackRoot]
            | T cbc b' z vz c' =>
              cases cbc with
              | R =>
                simp only [Option.some.injEq] at h; subst h
                have hsp : ¬ (blackRightSpine a2 = true ∧ blackLeftSpine b1 = true) :=
                  fun h' => by have := hbc.mpr h'; simp [blackRoot] at this
                simp only [blackRoot, blackRightSpine, blackLeftSpine, Bool.and_eq_true]
                grind
              | B =>
                cases hba1 : blackRoot a1 with
                | false =>
                  have hr := blackRoot_balLeft_of_red hba1 h
                  simp [hr, blackRightSpine, hba1]
                | true =>
                  have hr := blackRoot_balLeft_of_blackRoot hba1 (by simp) h
                  have hsp := hbc.mp rfl
                  rw [hr]
                  simp only [allBlackNode, blackRightSpine, blackLeftSpine, hba1, hsp,
                    Bool.and_true]
                  simp [blackRoot]

/-- On a non-empty black subtree with consistent black height, `Sf.del` returns a black-or-empty
root iff `blackDeficitPath` holds. -/
private theorem blackRoot_del_iff (k : Int) (f : Nat) :
    ∀ {a : Tree} {y vy : Int} {b o : Tree},
      consistentBlackHeight (T B a y vy b) = true →
      Sf.del k (T B a y vy b) f = some o →
      (blackRoot o = true ↔ blackDeficitPath k (T B a y vy b) = true) := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro a y vy b o ht h
    cases f with
    | zero => simp [Sf.del] at h
    | succ f' =>
      obtain ⟨ha, hb, hab⟩ := (consistentBlackHeight_T_iff B a y vy b).mp ht
      simp only [Sf.del, blackDeficitPath] at h ⊢
      by_cases hlt : k < y
      · simp only [hlt, ite_true] at h ⊢
        cases f' with
        | zero => simp [Sf.delLeft] at h
        | succ f'' =>
          cases a with
          | E =>
            simp only [Sf.delLeft, Bind.bind, Option.bind] at h
            cases hd : Sf.del k E f'' with
            | none => simp [hd] at h
            | some a' =>
              simp only [hd, Option.some.injEq] at h; subst h
              simp [blackRoot, blackDeficitPath]
          | T ca a1 ak av a2 =>
            cases ca with
            | R =>
              simp only [Sf.delLeft, Bind.bind, Option.bind] at h
              cases hd : Sf.del k (T R a1 ak av a2) f'' with
              | none => simp [hd] at h
              | some a' =>
                simp only [hd, Option.some.injEq] at h; subst h
                simp [blackRoot, blackDeficitPath]
            | B =>
              simp only [Sf.delLeft, Bind.bind, Option.bind] at h
              cases hd : Sf.del k (T B a1 ak av a2) f'' with
              | none => simp [hd] at h
              | some a' =>
                simp only [hd] at h
                have hiha := ih f'' (by omega) ha hd
                have hbne : b ≠ E := fun hbe => by subst hbe; simp [bh] at hab
                cases hba' : blackRoot a' with
                | false =>
                  have hr := blackRoot_balLeft_of_red hba' h
                  have hbd : blackDeficitPath k (T B a1 ak av a2) = false := by
                    cases hbd' : blackDeficitPath k (T B a1 ak av a2) with
                    | false => rfl
                    | true => have := hiha.mpr hbd'; simp [hba'] at this
                  simp [hr, hbd]
                | true =>
                  have hr := blackRoot_balLeft_of_blackRoot hba' hbne h
                  have hbd := hiha.mp hba'
                  simp [hr, hbd]
      · simp only [hlt, ite_false] at h ⊢
        by_cases hgt : y < k
        · simp only [hgt, ite_true] at h ⊢
          cases f' with
          | zero => simp [Sf.delRight] at h
          | succ f'' =>
            cases b with
            | E =>
              simp only [Sf.delRight, Bind.bind, Option.bind] at h
              cases hd : Sf.del k E f'' with
              | none => simp [hd] at h
              | some b' =>
                simp only [hd, Option.some.injEq] at h; subst h
                simp [blackRoot, blackDeficitPath]
            | T cb b1 bk bv b2 =>
              cases cb with
              | R =>
                simp only [Sf.delRight, Bind.bind, Option.bind] at h
                cases hd : Sf.del k (T R b1 bk bv b2) f'' with
                | none => simp [hd] at h
                | some b' =>
                  simp only [hd, Option.some.injEq] at h; subst h
                  simp [blackRoot, blackDeficitPath]
              | B =>
                simp only [Sf.delRight, Bind.bind, Option.bind] at h
                cases hd : Sf.del k (T B b1 bk bv b2) f'' with
                | none => simp [hd] at h
                | some b' =>
                  simp only [hd] at h
                  have hihb := ih f'' (by omega) hb hd
                  have hane : a ≠ E := fun hae => by subst hae; simp [bh] at hab
                  cases hbb' : blackRoot b' with
                  | false =>
                    have hr := blackRoot_balRight_of_red hbb' h
                    have hbd : blackDeficitPath k (T B b1 bk bv b2) = false := by
                      cases hbd' : blackDeficitPath k (T B b1 bk bv b2) with
                      | false => rfl
                      | true => have := hihb.mpr hbd'; simp [hbb'] at this
                    simp [hr, hbd]
                  | true =>
                    have hr := blackRoot_balRight_of_blackRoot hbb' hane h
                    have hbd := hihb.mp hbb'
                    simp [hr, hbd]
        · simp only [hgt, ite_false] at h ⊢
          rw [Bool.and_eq_true]
          exact blackRoot_join_iff fuel ha hb hab h

/-! ## Fix soundness (unconditional) -/

/-- When `hitsRedLeftSibling` is false on a tree with consistent black height, `Sb.del` and
`Sf.del` produce the exact same result for any fuel. -/
private theorem sb_del_eq_sf_del (k : Int) (f : Nat) :
    ∀ {t : Tree},
      consistentBlackHeight t = true →
      hitsRedLeftSibling k t = false →
      Sb_miscolor_balRight.del k t f = Sf.del k t f := by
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
        simp only [hitsRedLeftSibling] at hm
        simp only [Sb_miscolor_balRight.del, Sf.del]
        by_cases hlt : k < y
        · simp only [hlt, ite_true] at hm ⊢
          cases f' with
          | zero => rfl
          | succ f'' =>
            have hrec := ih f'' (by omega) ha hm
            cases a with
            | E => simp [Sb_miscolor_balRight.delLeft, Sf.delLeft, hrec]
            | T ca a1 ak av a2 =>
              cases ca with
              | R => simp [Sb_miscolor_balRight.delLeft, Sf.delLeft, hrec]
              | B =>
                simp only [Sb_miscolor_balRight.delLeft, Sf.delLeft, hrec, Bind.bind, Option.bind]
                cases Sf.del k (T B a1 ak av a2) f'' with
                | none => rfl
                | some a' => exact sb_balLeft_eq a' y vy b
        · simp only [hlt, ite_false] at hm ⊢
          by_cases hgt : y < k
          · simp only [hgt, ite_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hm ⊢
            obtain ⟨hguard, hmr⟩ := hm
            cases f' with
            | zero => rfl
            | succ f'' =>
              have hrec := ih f'' (by omega) hb hmr
              cases b with
              | E => simp [Sb_miscolor_balRight.delRight, Sf.delRight, hrec]
              | T cb b1 bk bv b2 =>
                cases cb with
                | R => simp [Sb_miscolor_balRight.delRight, Sf.delRight, hrec]
                | B =>
                  simp only [Sb_miscolor_balRight.delRight, Sf.delRight, hrec,
                    Bind.bind, Option.bind]
                  cases hd : Sf.del k (T B b1 bk bv b2) f'' with
                  | none => rfl
                  | some b' =>
                    apply sb_balRight_eq_of
                    rcases hguard with hnotred | hnotdef
                    · exact Or.inr hnotred
                    · left
                      cases hbb' : blackRoot b' with
                      | false => rfl
                      | true =>
                        have := (blackRoot_del_iff k f'' hb hd).mp hbb'
                        simp [hnotdef] at this
          · simp only [hgt, ite_false]
            exact sb_join_eq a b

/-- **FS**: on every valid non-member, the buggy and correct `delete` return the exact same
output (no fuel bound needed; does not use `RBT.Lib.Sf`). -/
theorem fix_soundness (x : Input) (hv : Valid x) (hm : member x = false) :
    Sb_miscolor_balRight.delete x.k x.t = Sf.delete x.k x.t := by
  have hh : consistentBlackHeight x.t = true := ((isRBT_iff x.t).mp hv).2.1
  simp only [Sb_miscolor_balRight.delete, Sf.delete, sb_del_eq_sf_del x.k fuel hh hm,
    Bind.bind, Option.bind]
  cases Sf.del x.k x.t fuel with
  | none => rfl
  | some t' => exact congrArg some (sb_blacken_eq t')

/-! ## Bug soundness (unconditional) -/

/-- When `a` has a black-or-empty root and `b` satisfies `noRedRed`, `balance B a x vx b` does not
rotate. -/
private theorem sb_balance_B_eq_T {a : Tree} {x vx : Int} {b : Tree}
    (ha : blackRoot a = true) (hb : noRedRed b = true) :
    Sb_miscolor_balRight.balance B a x vx b = T B a x vx b := by
  unfold Sb_miscolor_balRight.balance
  split
  · simp [blackRoot] at ha
  · simp [blackRoot] at ha
  · simp [noRedRed, blackRoot] at hb
  · simp [noRedRed, blackRoot] at hb
  · rfl

private theorem cbh_recolor (c1 c2 : Color) (l : Tree) (k v : Int) (r : Tree) :
    consistentBlackHeight (T c1 l k v r) = consistentBlackHeight (T c2 l k v r) := by
  simp [consistentBlackHeight, blackHeightGo]

private theorem cbh_blacken_eq (t : Tree) :
    consistentBlackHeight (Sb_miscolor_balRight.blacken t) = consistentBlackHeight t := by
  cases t with
  | E => rfl
  | T c l k v r => exact cbh_recolor B c l k v r

private theorem cbh_T_false_left (c : Color) {l : Tree} (k v : Int) (r : Tree)
    (hl : consistentBlackHeight l = false) :
    consistentBlackHeight (T c l k v r) = false := by
  simp [consistentBlackHeight, blackHeightGo] at hl ⊢
  simp [hl]

private theorem cbh_T_false_right (c : Color) (l : Tree) (k v : Int) {r : Tree}
    (hr : consistentBlackHeight r = false) :
    consistentBlackHeight (T c l k v r) = false := by
  simp [consistentBlackHeight, blackHeightGo] at hr ⊢
  simp [hr]

/-- Whenever `Sb.del` succeeds on a tree satisfying `consistentBlackHeight`, `noRedRed`, and
`hitsRedLeftSibling`, its output has a red root and violates `consistentBlackHeight`. -/
private theorem sb_del_hits_bad (k : Int) (f : Nat) :
    ∀ {t o : Tree},
      consistentBlackHeight t = true → noRedRed t = true →
      hitsRedLeftSibling k t = true →
      Sb_miscolor_balRight.del k t f = some o →
      blackRoot o = false ∧ consistentBlackHeight o = false := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro t o ht ct hm h
    cases f with
    | zero => simp [Sb_miscolor_balRight.del] at h
    | succ f' =>
      cases t with
      | E => simp [hitsRedLeftSibling] at hm
      | T c l y vy r =>
        obtain ⟨hl, hr, _⟩ := (consistentBlackHeight_T_iff c l y vy r).mp ht
        obtain ⟨cl, cr, _⟩ := (noRedRed_T_iff c l y vy r).mp ct
        simp only [hitsRedLeftSibling] at hm
        simp only [Sb_miscolor_balRight.del] at h
        by_cases hlt : k < y
        · simp only [hlt, ite_true] at hm h
          cases f' with
          | zero => simp [Sb_miscolor_balRight.delLeft] at h
          | succ f'' =>
            cases l with
            | E => simp [hitsRedLeftSibling] at hm
            | T cl' l1 lk lv l2 =>
              cases cl' with
              | R =>
                simp only [Sb_miscolor_balRight.delLeft, Bind.bind, Option.bind] at h
                cases hd : Sb_miscolor_balRight.del k (T R l1 lk lv l2) f'' with
                | none => simp [hd] at h
                | some a' =>
                  simp only [hd, Option.some.injEq] at h; subst h
                  have ⟨_, hcb⟩ := ih f'' (by omega) hl cl hm hd
                  exact ⟨rfl, cbh_T_false_left R y vy r hcb⟩
              | B =>
                simp only [Sb_miscolor_balRight.delLeft, Bind.bind, Option.bind] at h
                cases hd : Sb_miscolor_balRight.del k (T B l1 lk lv l2) f'' with
                | none => simp [hd] at h
                | some a' =>
                  simp only [hd] at h
                  have ⟨hred, hcb⟩ := ih f'' (by omega) hl cl hm hd
                  cases a' with
                  | E => simp [blackRoot] at hred
                  | T ca' a1 ak av a2 =>
                    cases ca' with
                    | B => simp [blackRoot] at hred
                    | R =>
                      simp only [Sb_miscolor_balRight.balLeft, Option.some.injEq] at h
                      subst h
                      have hcb' : consistentBlackHeight (T B a1 ak av a2) = false := by
                        rw [cbh_recolor B R]; exact hcb
                      exact ⟨rfl, cbh_T_false_left R y vy r hcb'⟩
        · simp only [hlt, ite_false] at hm h
          by_cases hgt : y < k
          · simp only [hgt, ite_true] at hm h
            cases f' with
            | zero => simp [Sb_miscolor_balRight.delRight] at h
            | succ f'' =>
              cases hmr : hitsRedLeftSibling k r with
              | true =>
                cases r with
                | E => simp [hitsRedLeftSibling] at hmr
                | T cr' r1 rk rv r2 =>
                  cases cr' with
                  | R =>
                    simp only [Sb_miscolor_balRight.delRight, Bind.bind, Option.bind] at h
                    cases hd : Sb_miscolor_balRight.del k (T R r1 rk rv r2) f'' with
                    | none => simp [hd] at h
                    | some b' =>
                      simp only [hd, Option.some.injEq] at h; subst h
                      have ⟨_, hcb⟩ := ih f'' (by omega) hr cr hmr hd
                      exact ⟨rfl, cbh_T_false_right R l y vy hcb⟩
                  | B =>
                    simp only [Sb_miscolor_balRight.delRight, Bind.bind, Option.bind] at h
                    cases hd : Sb_miscolor_balRight.del k (T B r1 rk rv r2) f'' with
                    | none => simp [hd] at h
                    | some b' =>
                      simp only [hd] at h
                      have ⟨hred, hcb⟩ := ih f'' (by omega) hr cr hmr hd
                      cases b' with
                      | E => simp [blackRoot] at hred
                      | T cb' b1 bk bv b2 =>
                        cases cb' with
                        | B => simp [blackRoot] at hred
                        | R =>
                          unfold Sb_miscolor_balRight.balRight at h
                          simp only [Option.some.injEq] at h; subst h
                          have hcb' : consistentBlackHeight (T B b1 bk bv b2) = false := by
                            rw [cbh_recolor B R]; exact hcb
                          exact ⟨rfl, cbh_T_false_right R l y vy hcb'⟩
              | false =>
                simp only [hmr, Bool.or_false, Bool.and_eq_true] at hm
                obtain ⟨hredl, hdef⟩ := hm
                cases r with
                | E => simp [blackDeficitPath] at hdef
                | T cr' r1 rk rv r2 =>
                  cases cr' with
                  | R => simp [blackDeficitPath] at hdef
                  | B =>
                    simp only [Sb_miscolor_balRight.delRight, Bind.bind, Option.bind] at h
                    rw [sb_del_eq_sf_del k f'' hr hmr] at h
                    cases hd : Sf.del k (T B r1 rk rv r2) f'' with
                    | none => simp [hd] at h
                    | some b' =>
                      simp only [hd] at h
                      have hbb' : blackRoot b' = true := (blackRoot_del_iff k f'' hr hd).mpr hdef
                      cases l with
                      | E => simp [isRedWithBlackRight] at hredl
                      | T cl' a x vx lr =>
                        cases cl' with
                        | B => simp [isRedWithBlackRight] at hredl
                        | R =>
                          cases lr with
                          | E => simp [isRedWithBlackRight] at hredl
                          | T clr b y' vy' c' =>
                            cases clr with
                            | R => simp [isRedWithBlackRight] at hredl
                            | B =>
                              have hbal :
                                  Sb_miscolor_balRight.balRight
                                      (T R a x vx (T B b y' vy' c')) y vy b' =
                                    some (T R (Sb_miscolor_balRight.balance B a x vx b)
                                      y' vy' (T B c' y vy b')) := by
                                cases b' with
                                | E => rfl
                                | T cb' _ _ _ _ =>
                                  cases cb' with
                                  | R => simp [blackRoot] at hbb'
                                  | B => rfl
                              rw [hbal] at h
                              simp only [Option.some.injEq] at h; subst h
                              obtain ⟨_, _, hbal_bh⟩ :=
                                (consistentBlackHeight_T_iff R a x vx (T B b y' vy' c')).mp hl
                              obtain ⟨hba, _, _, hnr_bc⟩ :=
                                (noRedRed_T_R a x vx (T B b y' vy' c')).mp cl
                              obtain ⟨hnr_b, _⟩ := (noRedRed_T_B b y' vy' c').mp hnr_bc
                              rw [sb_balance_B_eq_T hba hnr_b]
                              have hcb_ab : consistentBlackHeight (T B a x vx b) = false := by
                                cases hcb' : consistentBlackHeight (T B a x vx b) with
                                | false => rfl
                                | true =>
                                  have ⟨_, _, hab⟩ := (consistentBlackHeight_T_iff B a x vx b).mp hcb'
                                  simp [bh] at hbal_bh
                                  omega
                              exact ⟨rfl, cbh_T_false_left R y' vy' (T B c' y vy b') hcb_ab⟩
          · simp [hgt] at hm

/-- **BS**: on every valid member, `DeleteValid` fails on the buggy code (no fuel bound needed;
does not use `RBT.Lib.Sf`). -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  intro hp
  apply hp
  have hv' : isRBT x.t = true := hv
  obtain ⟨_, hh, hc⟩ := (isRBT_iff x.t).mp hv'
  simp only [SpecSb_miscolor_balRight.prop_DeleteValid, implies, hv', ite_true,
    Sb_miscolor_balRight.delete, Bind.bind, Option.bind]
  cases hd : Sb_miscolor_balRight.del x.k x.t fuel with
  | none => rfl
  | some o =>
    have ⟨_, hcb⟩ := sb_del_hits_bad x.k fuel hh hc hm hd
    have hcb' : consistentBlackHeight (Sb_miscolor_balRight.blacken o) = false := by
      rw [cbh_blacken_eq]; exact hcb
    simp [isRBT, hcb']

/-! ## Fix correctness (restricted to `2 * Sf.size x.t < fuel`; refuted without a fuel bound) -/

/-- **FC (RESTRICTED)**: under the fuel bound `2 * Sf.size x.t < fuel`, `DeleteValid` holds on the
correct code at every valid input (from `RBT.SpecSf.prop_DeleteValid_valid`; `member` is unused). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true)
    (hf : 2 * Sf.size x.t < fuel) : Pf x := by
  unfold Pf Holds
  rw [SpecSf.prop_DeleteValid_valid hv hf x.k]
  decide

/-- Under the fuel bound, `member` is also the exact set of valid inputs where `Sb` and `Sf`
differ (so `¬ member` is an exact footprint within the fuel bound). -/
theorem fix_changes_output (x : Input) (hv : Valid x) (hm : member x = true)
    (hf : 2 * Sf.size x.t < fuel) :
    Sb_miscolor_balRight.delete x.k x.t ≠ Sf.delete x.k x.t := by
  intro heq
  apply bug_soundness x hv hm
  unfold P Holds SpecSb_miscolor_balRight.prop_DeleteValid
  rw [heq]
  exact fix_correctness x hv hm hf

/-! ### Refutation of unconditional FC (fuel exhaustion on a valid member) -/

private theorem two_pow_int_ge_one (n : Nat) : (1 : Int) ≤ (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

/-- Complete all-black BST of height / black height `n` holding keys `lo .. lo + 2^n - 2`. -/
def completeBlack (lo : Int) : Nat → Tree
  | 0 => E
  | n + 1 =>
    let half : Int := (2 : Int) ^ n
    T B (completeBlack lo n) (lo + half - 1) 0 (completeBlack (lo + half) n)

private theorem completeBlack_inv (n : Nat) :
    ∀ lo : Int,
      isBST (completeBlack lo n) = true ∧
      (∀ p ∈ toList (completeBlack lo n), lo ≤ p.1 ∧ p.1 < lo + (2 : Int) ^ n - 1) ∧
      consistentBlackHeight (completeBlack lo n) = true ∧
      bh (completeBlack lo n) = n ∧
      noRedRed (completeBlack lo n) = true ∧
      blackRoot (completeBlack lo n) = true := by
  induction n with
  | zero =>
    intro lo
    simp [completeBlack, isBST, toList, consistentBlackHeight, blackHeightGo, bh, noRedRed,
      blackRoot]
  | succ n ih =>
    intro lo
    have hpow : (1 : Int) ≤ (2 : Int) ^ n := two_pow_int_ge_one n
    have hpow2 : (2 : Int) ^ (n + 1) = (2 : Int) ^ n + (2 : Int) ^ n := by rw [Int.pow_succ]; omega
    obtain ⟨hl_bst, hl_mem, hl_cbh, hl_bh, hl_nrr, _⟩ := ih lo
    obtain ⟨hr_bst, hr_mem, hr_cbh, hr_bh, hr_nrr, _⟩ := ih (lo + (2 : Int) ^ n)
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [completeBlack, isBST_T_iff]
      refine ⟨hl_bst, hr_bst, ?_, ?_⟩
      · intro p hp; have := hl_mem p hp; omega
      · intro p hp; have := hr_mem p hp; omega
    · intro p hp
      simp only [completeBlack, toList, List.append_assoc, List.singleton_append,
        List.mem_append, List.mem_cons] at hp
      rcases hp with h | rfl | h
      · have := hl_mem p h; omega
      · omega
      · have := hr_mem p h; omega
    · rw [completeBlack, consistentBlackHeight_T_iff]
      exact ⟨hl_cbh, hr_cbh, by omega⟩
    · simp [completeBlack, bh, hl_bh]
    · rw [completeBlack, noRedRed_T_B]
      exact ⟨hl_nrr, hr_nrr⟩

private theorem allBlackNode_completeBlack (lo : Int) {n : Nat} (hn : 1 ≤ n) :
    allBlackNode (completeBlack lo n) = true := by
  cases n with
  | zero => omega
  | succ m =>
    have h1 := (completeBlack_inv m lo).2.2.2.2.2
    have h2 := (completeBlack_inv m (lo + (2 : Int) ^ m)).2.2.2.2.2
    simp [completeBlack, allBlackNode, h1, h2]

private theorem blackDeficitPath_completeBlack (n : Nat) :
    ∀ (lo : Int), 1 ≤ n → blackDeficitPath lo (completeBlack lo n) = true := by
  induction n with
  | zero => intro _ h; omega
  | succ m ih =>
    intro lo _
    cases m with
    | zero =>
      simp [completeBlack, blackDeficitPath, blackRightSpine, blackLeftSpine]
    | succ k =>
      have hpow : (2 : Int) ≤ (2 : Int) ^ (k + 1) := by
        have := two_pow_int_ge_one k
        rw [Int.pow_succ]; omega
      have hlt : lo < lo + (2 : Int) ^ (k + 1) - 1 := by omega
      have hright := allBlackNode_completeBlack (lo + (2 : Int) ^ (k + 1)) (n := k + 1) (by omega)
      have hleft := ih lo (by omega)
      unfold completeBlack
      simp only [blackDeficitPath, hlt, ite_true, Bool.and_eq_true]
      exact ⟨hright, hleft⟩

private theorem sf_del_completeBlack_none (n : Nat) :
    ∀ (lo : Int) (f : Nat), 1 ≤ n → f ≤ 2 * (n - 1) →
      Sf.del lo (completeBlack lo n) f = none := by
  induction n with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro lo f _ hf
    cases m with
    | zero =>
      have hf0 : f = 0 := by omega
      subst hf0; rfl
    | succ k =>
      cases f with
      | zero => rfl
      | succ f' =>
        have hpow : (2 : Int) ≤ (2 : Int) ^ (k + 1) := by
          have := two_pow_int_ge_one k
          rw [Int.pow_succ]; omega
        have hlt : lo < lo + (2 : Int) ^ (k + 1) - 1 := by omega
        have hstep : completeBlack lo (k + 2) =
            T B (completeBlack lo (k + 1)) (lo + (2 : Int) ^ (k + 1) - 1) 0
              (completeBlack (lo + (2 : Int) ^ (k + 1)) (k + 1)) := rfl
        rw [hstep]
        simp only [Sf.del, hlt, ite_true]
        cases f' with
        | zero => rfl
        | succ f'' =>
          have hrec : Sf.del lo (completeBlack lo (k + 1)) f'' = none :=
            ih lo f'' (by omega) (by omega)
          have hsub : completeBlack lo (k + 1) =
              T B (completeBlack lo k) (lo + (2 : Int) ^ k - 1) 0
                (completeBlack (lo + (2 : Int) ^ k) k) := rfl
          rw [hsub] at hrec ⊢
          simp [Sf.delLeft, hrec]

/-- Parametric symbolic witness for FC without a fuel bound: a valid RBT of black height `m + 1`
(height `m + 2`) whose root turns right past a red left child into `completeBlack _ m`. -/
def fcInput (m : Nat) : Input :=
  let s : Int := (2 : Int) ^ m
  let l := T R (completeBlack 0 m) (s - 1) 0 (completeBlack s m)
  let r := completeBlack (2 * s) m
  ⟨T B l (2 * s - 1) 0 r, 2 * s⟩

private theorem fcInput_refutes {m : Nat} (hm1 : 1 ≤ m) (hm2 : fuel ≤ 2 * m) :
    Valid (fcInput m) ∧ member (fcInput m) = true ∧ ¬ Pf (fcInput m) := by
  have hpow : (1 : Int) ≤ (2 : Int) ^ m := two_pow_int_ge_one m
  obtain ⟨h1_bst, h1_mem, h1_cbh, h1_bh, h1_nrr, h1_br⟩ := completeBlack_inv m 0
  obtain ⟨h2_bst, h2_mem, h2_cbh, h2_bh, h2_nrr, h2_br⟩ := completeBlack_inv m ((2 : Int) ^ m)
  obtain ⟨h3_bst, h3_mem, h3_cbh, h3_bh, h3_nrr, _⟩ := completeBlack_inv m (2 * (2 : Int) ^ m)
  have hl_bst :
      isBST (T R (completeBlack 0 m) ((2 : Int) ^ m - 1) 0 (completeBlack ((2 : Int) ^ m) m)) =
        true := by
    rw [isBST_T_iff]
    refine ⟨h1_bst, h2_bst, ?_, ?_⟩
    · intro p hp; have := h1_mem p hp; omega
    · intro p hp; have := h2_mem p hp; omega
  have hl_cbh :
      consistentBlackHeight
        (T R (completeBlack 0 m) ((2 : Int) ^ m - 1) 0 (completeBlack ((2 : Int) ^ m) m)) =
        true :=
    (consistentBlackHeight_T_iff R _ _ _ _).mpr ⟨h1_cbh, h2_cbh, by omega⟩
  have hl_nrr :
      noRedRed
        (T R (completeBlack 0 m) ((2 : Int) ^ m - 1) 0 (completeBlack ((2 : Int) ^ m) m)) =
        true :=
    (noRedRed_T_R _ _ _ _).mpr ⟨h1_br, h2_br, h1_nrr, h2_nrr⟩
  have hv : Valid (fcInput m) := by
    rw [Valid, fcInput, isRBT_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [isBST_T_iff]
      refine ⟨hl_bst, h3_bst, ?_, ?_⟩
      · intro p hp
        simp only [toList, List.append_assoc, List.singleton_append,
          List.mem_append, List.mem_cons] at hp
        rcases hp with h | rfl | h
        · have := h1_mem p h; omega
        · omega
        · have := h2_mem p h; omega
      · intro p hp; have := h3_mem p hp; omega
    · rw [consistentBlackHeight_T_iff]
      exact ⟨hl_cbh, h3_cbh, by simp [bh, h1_bh, h3_bh]⟩
    · exact (noRedRed_T_B _ _ _ _).mpr ⟨hl_nrr, h3_nrr⟩
  have hredl :
      isRedWithBlackRight
        (T R (completeBlack 0 m) ((2 : Int) ^ m - 1) 0 (completeBlack ((2 : Int) ^ m) m)) =
        true := by
    cases m with
    | zero => omega
    | succ m' => rfl
  have hdef : blackDeficitPath (2 * (2 : Int) ^ m) (completeBlack (2 * (2 : Int) ^ m) m) = true :=
    blackDeficitPath_completeBlack m (2 * (2 : Int) ^ m) hm1
  have hgt : 2 * (2 : Int) ^ m - 1 < 2 * (2 : Int) ^ m := by omega
  have hnlt : ¬ (2 * (2 : Int) ^ m < 2 * (2 : Int) ^ m - 1) := by omega
  have hm : member (fcInput m) = true := by
    simp only [member, fcInput, hitsRedLeftSibling, hnlt, hgt, ite_false, ite_true, hredl, hdef,
      Bool.and_self, Bool.true_or]
  have hdel :
      Sf.del (2 * (2 : Int) ^ m)
        (T B (T R (completeBlack 0 m) ((2 : Int) ^ m - 1) 0 (completeBlack ((2 : Int) ^ m) m))
          (2 * (2 : Int) ^ m - 1) 0 (completeBlack (2 * (2 : Int) ^ m) m)) fuel = none := by
    have hfuel : fuel = (fuel - 2) + 2 := rfl
    rw [hfuel]
    simp only [Sf.del, hnlt, hgt, ite_false, ite_true]
    have hrec : Sf.del (2 * (2 : Int) ^ m) (completeBlack (2 * (2 : Int) ^ m) m) (fuel - 2) =
        none :=
      sf_del_completeBlack_none m (2 * (2 : Int) ^ m) (fuel - 2) hm1 (by rw [fuel] at hm2 ⊢; omega)
    cases m with
    | zero => omega
    | succ m' =>
      have hrsub :
          completeBlack (2 * (2 : Int) ^ (m' + 1)) (m' + 1) =
            T B (completeBlack (2 * (2 : Int) ^ (m' + 1)) m')
              (2 * (2 : Int) ^ (m' + 1) + (2 : Int) ^ m' - 1) 0
              (completeBlack (2 * (2 : Int) ^ (m' + 1) + (2 : Int) ^ m') m') := rfl
      rw [hrsub] at hrec ⊢
      simp [Sf.delRight, hrec]
  have hnpf : ¬ Pf (fcInput m) := by
    intro hpf
    apply hpf
    have hv' :
        isRBT
          (T B (T R (completeBlack 0 m) ((2 : Int) ^ m - 1) 0 (completeBlack ((2 : Int) ^ m) m))
            (2 * (2 : Int) ^ m - 1) 0 (completeBlack (2 * (2 : Int) ^ m) m)) = true := hv
    simp only [fcInput, SpecSf.prop_DeleteValid, implies, hv', ite_true,
      Sf.delete, hdel, Bind.bind, Option.bind]
  exact ⟨hv, hm, hnpf⟩

/-- Concrete witness at `m = fuel / 2 = 50000` refuting unconditional FC. -/
def fcWitness : Input := fcInput (fuel / 2)

/-- **FC (without fuel bound) is REFUTED**: `fcWitness` is a valid member where `Sf.delete`
exhausts `fuel = 100000` and returns `none`, so `prop_DeleteValid` is `some false`. -/
theorem fix_correctness_refuted_without_fuel :
    ∃ x, Valid x ∧ member x = true ∧ ¬ Pf x :=
  ⟨fcWitness, fcInput_refutes (by rw [fuel]; omega) (by rw [fuel]; omega)⟩

end RBT.Claims.miscolor_balRight
