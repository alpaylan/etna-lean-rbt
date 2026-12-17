import EtnaLean.RBT.Claims.delete_5.Pred
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/delete_5: bug soundness, fix correctness, and fix soundness

S = `delete x.k x.t`. The mutant `Sb_delete_5.del` swaps the comparison branches: `y < x` calls
`delLeft` and `x < y` calls `delRight`. On any valid RBT, descending the wrong side walks into a
subtree where `x.k` cannot occur, so `del` never hits `join` and every balancing step preserves
`toList`; hence deleting a non-root key either exhausts fuel (`none`) or leaves `toList`
unchanged. b = `member`: `x.k` occurs in a proper (left or right) subtree of `x.t`.

- **BS** (`bug_soundness`): **PROVED** unconditionally (no fuel bound needed; uses only `Lib.Tree`
  and `Lib.AList`, not `Lib.Sf`).
- **FC** (`fix_correctness`): **RESTRICTED** to `2 * Sf.size x.t < fuel` (via `Lib.Sf`), and
  **REFUTED** without the fuel bound (`fix_correctness_refuted_without_fuel`, witness
  `fullBlack 50001 0`, `k = 0`).
- **FS** (`fix_soundness`, `fix_soundness_height`): **RESTRICTED** to `2 * height x.t < fuel`
  (and hence `2 * Sf.size x.t < fuel`; uses no `Lib.Sf` correctness theorems), and **REFUTED**
  without the fuel bound (`fix_soundness_refuted_without_fuel`, witness `altRight 25000 0`,
  `k = -1`, where `Sf` descends the length-25000 all-black left spine and succeeds while `Sb`
  descends the length-50000 alternating black-red right spine and runs out of fuel).
- **Exact footprint** (`footprint_exact`): under `2 * Sf.size x.t < fuel`, `r = ¬b` is an exact,
  pure-input footprint (`member x = false → Sb = Sf` and `member x = true → Sb ≠ Sf`).
-/

namespace RBT.Claims.delete_5
open RBT Color Tree RBT.SpecLib Etna

/-! ## Predicate `hasKey` / `member` and tree height -/

theorem hasKey_eq_true_iff (k : Int) (t : Tree) :
    hasKey k t = true ↔ ∃ v, (k, v) ∈ toList t := by
  induction t with
  | E => simp [hasKey, toList]
  | T c l y vy r ihl ihr =>
    simp only [hasKey, Bool.or_eq_true, decide_eq_true_eq, ihl, ihr, toList,
      List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons]
    constructor
    · rintro ((rfl | ⟨v, hv⟩) | ⟨v, hv⟩)
      · exact ⟨vy, Or.inr (Or.inl rfl)⟩
      · exact ⟨v, Or.inl hv⟩
      · exact ⟨v, Or.inr (Or.inr hv)⟩
    · rintro ⟨v, hv | hv | hv⟩
      · exact Or.inl (Or.inr ⟨v, hv⟩)
      · cases hv; exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨v, hv⟩

theorem hasKey_eq_false_iff (k : Int) (t : Tree) :
    hasKey k t = false ↔ ∀ p ∈ toList t, p.1 ≠ k := by
  rw [Bool.eq_false_iff, ne_eq, hasKey_eq_true_iff]
  constructor
  · intro h p hp heq
    exact h ⟨p.2, heq ▸ hp⟩
  · rintro h ⟨v, hv⟩
    exact h (k, v) hv rfl

/-- Height of a tree (maximum root-to-leaf path length). -/
def height : Tree → Nat
  | E => 0
  | T _ l _ _ r => 1 + max (height l) (height r)

theorem height_le_size (t : Tree) : height t ≤ Sf.size t := by
  induction t with
  | E => simp [height, Sf.size]
  | T c l k v r ihl ihr =>
    simp only [height, Sf.size]
    omega

theorem fuel_eq_succ : fuel = 99999 + 1 := rfl

/-! ## Bug soundness (no fuel bound, no `Lib.Sf` dependency) -/

theorem toList_sb_blacken (t : Tree) : toList (Sb_delete_5.blacken t) = toList t := by
  cases t <;> rfl

theorem toList_sb_redden {t t' : Tree} (h : Sb_delete_5.redden t = some t') :
    toList t' = toList t := by
  cases t with
  | E => simp [Sb_delete_5.redden] at h
  | T c l k v r =>
    cases c with
    | R => simp [Sb_delete_5.redden] at h
    | B =>
      simp only [Sb_delete_5.redden, Option.some.injEq] at h
      subst h
      rfl

theorem toList_sb_balance (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    toList (Sb_delete_5.balance c l k v r) = toList l ++ [(k, v)] ++ toList r := by
  unfold Sb_delete_5.balance
  split <;> simp [toList, List.append_assoc]

theorem toList_sb_balLeft {l : Tree} {k v : Int} {r t' : Tree}
    (h : Sb_delete_5.balLeft l k v r = some t') :
    toList t' = toList l ++ [(k, v)] ++ toList r := by
  unfold Sb_delete_5.balLeft at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp [toList, List.append_assoc]
  · simp only [Option.some.injEq] at h
    subst h
    simp [toList_sb_balance, toList, List.append_assoc]
  · simp only [Bind.bind, Option.bind] at h
    split at h
    · simp at h
    · next hred =>
      simp only [Option.some.injEq] at h
      subst h
      simp [toList_sb_balance, toList, toList_sb_redden hred, List.append_assoc]
  · simp at h

theorem toList_sb_balRight {l : Tree} {k v : Int} {r t' : Tree}
    (h : Sb_delete_5.balRight l k v r = some t') :
    toList t' = toList l ++ [(k, v)] ++ toList r := by
  unfold Sb_delete_5.balRight at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp [toList, List.append_assoc]
  · simp only [Option.some.injEq] at h
    subst h
    simp [toList_sb_balance, toList, List.append_assoc]
  · simp only [Bind.bind, Option.bind] at h
    split at h
    · simp at h
    · next hred =>
      simp only [Option.some.injEq] at h
      subst h
      simp [toList_sb_balance, toList, toList_sb_redden hred, List.append_assoc]
  · simp at h

/-- Whenever `x` does not occur in a tree, any successful `Sb_delete_5.del`/`delLeft`/`delRight`
call preserves the in-order binding list (for any fuel `f`). -/
theorem toList_sb_del_absent (x : Int) (f : Nat) :
    (∀ {t t' : Tree}, hasKey x t = false → Sb_delete_5.del x t f = some t' →
      toList t' = toList t) ∧
    (∀ {dl : Tree} {dy dvy : Int} {dr t' : Tree}, hasKey x dl = false →
      Sb_delete_5.delLeft x dl dy dvy dr f = some t' →
      toList t' = toList dl ++ [(dy, dvy)] ++ toList dr) ∧
    (∀ {dl : Tree} {dy dvy : Int} {dr t' : Tree}, hasKey x dr = false →
      Sb_delete_5.delRight x dl dy dvy dr f = some t' →
      toList t' = toList dl ++ [(dy, dvy)] ++ toList dr) := by
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro t t' _ h; simp [Sb_delete_5.del] at h
    · intro dl dy dvy dr t' _ h; simp [Sb_delete_5.delLeft] at h
    · intro dl dy dvy dr t' _ h; simp [Sb_delete_5.delRight] at h
  | succ f ih =>
    obtain ⟨ihd, ihl, ihr⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hnot h
      cases t with
      | E =>
        simp only [Sb_delete_5.del, Option.some.injEq] at h; subst h; rfl
      | T c a y vy b =>
        simp only [hasKey, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnot
        obtain ⟨⟨hne, hna⟩, hnb⟩ := hnot
        simp only [Sb_delete_5.del] at h
        split at h
        · exact ihl hna h
        · split at h
          · exact ihr hnb h
          · omega
    · intro dl dy dvy dr t' hnot h
      cases dl with
      | E =>
        simp only [Sb_delete_5.delLeft] at h
        cases hd : Sb_delete_5.del x E f with
        | none => simp [hd] at h
        | some s =>
          simp only [hd, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
          simp [toList, ihd hnot hd]
      | T cl al ax avx ar =>
        cases cl with
        | R =>
          simp only [Sb_delete_5.delLeft] at h
          cases hd : Sb_delete_5.del x (T R al ax avx ar) f with
          | none => simp [hd] at h
          | some s =>
            simp only [hd, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
            simp [toList, ihd hnot hd]
        | B =>
          simp only [Sb_delete_5.delLeft] at h
          cases hd : Sb_delete_5.del x (T B al ax avx ar) f with
          | none => simp [hd] at h
          | some s =>
            simp only [hd, Bind.bind, Option.bind] at h
            rw [toList_sb_balLeft h, ihd hnot hd]
    · intro dl dy dvy dr t' hnot h
      cases dr with
      | E =>
        simp only [Sb_delete_5.delRight] at h
        cases hd : Sb_delete_5.del x E f with
        | none => simp [hd] at h
        | some s =>
          simp only [hd, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
          simp [toList, ihd hnot hd]
      | T cr bl bx bvx br =>
        cases cr with
        | R =>
          simp only [Sb_delete_5.delRight] at h
          cases hd : Sb_delete_5.del x (T R bl bx bvx br) f with
          | none => simp [hd] at h
          | some s =>
            simp only [hd, Bind.bind, Option.bind, Option.some.injEq] at h; subst h
            simp [toList, ihd hnot hd]
        | B =>
          simp only [Sb_delete_5.delRight] at h
          cases hd : Sb_delete_5.del x (T B bl bx bvx br) f with
          | none => simp [hd] at h
          | some s =>
            simp only [hd, Bind.bind, Option.bind] at h
            rw [toList_sb_balRight h, ihd hnot hd]

/-- On a BST member, `Sb_delete_5.del` steps into the opposite subtree (where `x.k` is absent),
so whenever it returns `some t'`, the in-order list is unchanged. -/
theorem toList_sb_del_member {x : Input} {f : Nat} {t' : Tree}
    (hbst : isBST x.t = true) (hm : member x = true)
    (hd : Sb_delete_5.del x.k x.t f = some t') :
    toList t' = toList x.t := by
  cases f with
  | zero => simp [Sb_delete_5.del] at hd
  | succ f' =>
    cases ht : x.t with
    | E => simp [member, ht] at hm
    | T c l y vy r =>
      rw [ht] at hbst hd
      simp only [member, ht, Bool.or_eq_true] at hm
      obtain ⟨_, _, hlk, hrk⟩ := (isBST_T_iff c l y vy r).mp hbst
      simp only [Sb_delete_5.del] at hd
      rcases hm with hl | hr
      · obtain ⟨v, hv⟩ := (hasKey_eq_true_iff x.k l).mp hl
        have hlt : x.k < y := hlk (x.k, v) hv
        have hnotgt : ¬ (y < x.k) := by omega
        have hnr : hasKey x.k r = false :=
          (hasKey_eq_false_iff x.k r).mpr (fun p hp => by have := hrk p hp; omega)
        simp only [hnotgt, hlt, ite_false, ite_true] at hd
        exact (toList_sb_del_absent x.k f').2.2 hnr hd
      · obtain ⟨v, hv⟩ := (hasKey_eq_true_iff x.k r).mp hr
        have hgt : y < x.k := hrk (x.k, v) hv
        have hnl : hasKey x.k l = false :=
          (hasKey_eq_false_iff x.k l).mpr (fun p hp => by have := hlk p hp; omega)
        simp only [hgt, ite_true] at hd
        exact (toList_sb_del_absent x.k f').2.1 hnl hd

/-- On any valid member, `prop_DeleteModel` fails on `Sb_delete_5` (regardless of fuel). -/
theorem sb_prop_DeleteModel_fails {x : Input} (hv : Valid x) (hm : member x = true) :
    SpecSb_delete_5.prop_DeleteModel x.t x.k = some false := by
  have hbst : isBST x.t = true := ((isRBT_iff x.t).mp hv).1
  simp only [SpecSb_delete_5.prop_DeleteModel, implies, show isRBT x.t = true from hv, ite_true]
  cases hdel : Sb_delete_5.delete x.k x.t with
  | none => rfl
  | some t' =>
    simp only [Sb_delete_5.delete, Bind.bind, Option.bind] at hdel
    cases hd : Sb_delete_5.del x.k x.t fuel with
    | none => simp [hd] at hdel
    | some t0 =>
      simp only [hd, Option.some.injEq] at hdel
      subst hdel
      have hlist : toList (Sb_delete_5.blacken t0) = toList x.t := by
        rw [toList_sb_blacken, toList_sb_del_member hbst hm hd]
      have hmem : ∃ v, (x.k, v) ∈ toList x.t := by
        cases ht : x.t with
        | E => simp [member, ht] at hm
        | T c l y vy r =>
          simp only [member, ht, Bool.or_eq_true] at hm
          rcases hm with hl | hr
          · obtain ⟨v, hv⟩ := (hasKey_eq_true_iff x.k l).mp hl
            exact ⟨v, by simp [toList, hv]⟩
          · obtain ⟨v, hv⟩ := (hasKey_eq_true_iff x.k r).mp hr
            exact ⟨v, by simp [toList, hv]⟩
      have hneq : toList (Sb_delete_5.blacken t0) ≠ deleteKey x.k (toList x.t) := by
        intro heq
        obtain ⟨v, hv'⟩ := hmem
        rw [hlist] at heq
        have hmem' : (x.k, v) ∈ deleteKey x.k (toList x.t) := heq ▸ hv'
        exact (mem_deleteKey.mp hmem').2 rfl
      simp [eqb, hneq]

/-- **BS**: on every valid RBT where `x.k` is a non-root key, `P` fails on `Sb_delete_5`. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x :=
  fun ⟨_, hmodel⟩ => hmodel (sb_prop_DeleteModel_fails hv hm)

/-! ## Fix correctness (restricted to `2 * Sf.size x.t < fuel`) -/

/-- **FC (RESTRICTED)**: on every valid RBT within the library fuel bound `2 * Sf.size x.t < fuel`,
`Pf` holds on `Sf` (holds for all valid inputs, not only members). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true)
    (hf : 2 * Sf.size x.t < fuel) : Pf x :=
  ⟨fun k2 => by simp [Holds, SpecSf.prop_DeletePost_valid hv hf],
   by simp [Holds, SpecSf.prop_DeleteModel_valid hv hf]⟩

/-! ## Fix soundness (restricted to `2 * height x.t < fuel`, hence `2 * Sf.size x.t < fuel`) -/

theorem sb_blacken_eq_sf (t : Tree) : Sb_delete_5.blacken t = Sf.blacken t := by
  cases t <;> rfl

theorem sb_redden_eq_sf (t : Tree) : Sb_delete_5.redden t = Sf.redden t := by
  cases t with
  | E => rfl
  | T c _ _ _ _ => cases c <;> rfl

theorem sb_balance_eq_sf (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    Sb_delete_5.balance c l k v r = Sf.balance c l k v r := by
  unfold Sb_delete_5.balance Sf.balance
  split
  all_goals split <;> first | rfl | grind

theorem sb_balLeft_eq_sf (l : Tree) (k v : Int) (r : Tree) :
    Sb_delete_5.balLeft l k v r = Sf.balLeft l k v r := by
  cases l with
  | E =>
    cases r with
    | E => rfl
    | T cr r1 rk rv r2 =>
      cases cr with
      | B => simp [Sb_delete_5.balLeft, Sf.balLeft, sb_balance_eq_sf]
      | R =>
        cases r1 with
        | E => rfl
        | T c1 _ _ _ _ =>
          cases c1 with
          | R => rfl
          | B => simp [Sb_delete_5.balLeft, Sf.balLeft, sb_balance_eq_sf, sb_redden_eq_sf]
  | T cl l1 lk lv l2 =>
    cases cl with
    | R => rfl
    | B =>
      cases r with
      | E => rfl
      | T cr r1 rk rv r2 =>
        cases cr with
        | B => simp [Sb_delete_5.balLeft, Sf.balLeft, sb_balance_eq_sf]
        | R =>
          cases r1 with
          | E => rfl
          | T c1 _ _ _ _ =>
            cases c1 with
            | R => rfl
            | B => simp [Sb_delete_5.balLeft, Sf.balLeft, sb_balance_eq_sf, sb_redden_eq_sf]

theorem sb_join__eq_sf (f : Nat) :
    ∀ a b : Tree, Sb_delete_5._join a b f = Sf._join a b f := by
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
        · simp only [Sb_delete_5._join, Sf._join, ih]
          cases Sf._join a2 b1 f with
          | none => rfl
          | some bc => cases bc with | E => rfl | T cbc _ _ _ _ => cases cbc <;> rfl
        · simp only [Sb_delete_5._join, Sf._join, ih]
        · simp only [Sb_delete_5._join, Sf._join, ih]
        · simp only [Sb_delete_5._join, Sf._join, ih, sb_balLeft_eq_sf]
          cases Sf._join a2 b1 f with
          | none => rfl
          | some bc => cases bc with | E => rfl | T cbc _ _ _ _ => cases cbc <;> rfl

theorem sb_join_eq_sf (a b : Tree) : Sb_delete_5.join a b = Sf.join a b :=
  sb_join__eq_sf fuel a b

/-- Redden a black root; leave `E` and red roots unchanged. -/
def rd : Tree → Tree
  | T B l k v r => T R l k v r
  | t => t

theorem sb_balRight_red (a : Tree) (k v : Int) (b : Tree) (bk bv : Int) (c : Tree) :
    Sb_delete_5.balRight a k v (T R b bk bv c) = some (T R a k v (T B b bk bv c)) := by
  cases a with
  | E => rfl
  | T ca a1 ak av a2 =>
    cases ca with
    | B => rfl
    | R =>
      cases a2 with
      | E => rfl
      | T ca2 _ _ _ _ => cases ca2 <;> rfl

theorem sf_balRight_red (a : Tree) (k v : Int) (b : Tree) (bk bv : Int) (c : Tree) :
    Sf.balRight a k v (T R b bk bv c) = some (T R a k v (T B b bk bv c)) := by
  cases a with
  | E => rfl
  | T ca a1 ak av a2 =>
    cases ca with
    | B => rfl
    | R =>
      cases a2 with
      | E => rfl
      | T ca2 _ _ _ _ => cases ca2 <;> rfl

/-- With `2 * height t < f`, deleting an absent key returns `some (rd t)` in both `Sb_delete_5`
and `Sf` (no RBT/BST invariant needed). -/
theorem del_absent_both (x : Int) (f : Nat) :
    ∀ t : Tree, hasKey x t = false → 2 * height t < f →
      Sb_delete_5.del x t f = some (rd t) ∧ Sf.del x t f = some (rd t) := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro t hnot hf
    cases f with
    | zero => omega
    | succ f' =>
      cases t with
      | E => exact ⟨rfl, rfl⟩
      | T c a y vy b =>
        simp only [height] at hf
        cases f' with
        | zero => omega
        | succ f'' =>
          simp only [hasKey, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnot
          obtain ⟨⟨hne, hna⟩, hnb⟩ := hnot
          obtain ⟨hsa, hfa⟩ := ih f'' (by omega) a hna (by omega)
          obtain ⟨hsb, hfb⟩ := ih f'' (by omega) b hnb (by omega)
          have hrd : rd (T c a y vy b) = T R a y vy b := by cases c <;> rfl
          rw [hrd]
          constructor
          · simp only [Sb_delete_5.del]
            by_cases hgt : y < x
            · simp only [hgt, ite_true]
              cases a with
              | E => simp [Sb_delete_5.delLeft, hsa, rd]
              | T ca al ax avx ar =>
                cases ca <;> simp [Sb_delete_5.delLeft, hsa, rd, Sb_delete_5.balLeft]
            · have hlt : x < y := by omega
              simp only [hgt, hlt, ite_false, ite_true]
              cases b with
              | E => simp [Sb_delete_5.delRight, hsb, rd]
              | T cb bl bx bvx br =>
                cases cb with
                | R => simp [Sb_delete_5.delRight, hsb, rd]
                | B => simp [Sb_delete_5.delRight, hsb, rd, sb_balRight_red]
          · simp only [Sf.del]
            by_cases hlt : x < y
            · simp only [hlt, ite_true]
              cases a with
              | E => simp [Sf.delLeft, hfa, rd]
              | T ca al ax avx ar =>
                cases ca <;> simp [Sf.delLeft, hfa, rd, Sf.balLeft]
            · have hgt : y < x := by omega
              simp only [hlt, hgt, ite_false, ite_true]
              cases b with
              | E => simp [Sf.delRight, hfb, rd]
              | T cb bl bx bvx br =>
                cases cb with
                | R => simp [Sf.delRight, hfb, rd]
                | B => simp [Sf.delRight, hfb, rd, sf_balRight_red]

/-- **FS (RESTRICTED to height bound)**: whenever `member x = false` and `2 * height x.t < fuel`,
the buggy and fixed `delete` return the exact same `Option Tree`. -/
theorem fix_soundness_height (x : Input) (_hv : Valid x) (hm : member x = false)
    (hf : 2 * height x.t < fuel) :
    Sb_delete_5.delete x.k x.t = Sf.delete x.k x.t := by
  cases ht : x.t with
  | E =>
    simp [Sb_delete_5.delete, Sf.delete, fuel_eq_succ, Sb_delete_5.del, Sf.del, sb_blacken_eq_sf]
  | T c l y vy r =>
    rw [ht] at hf
    simp only [member, ht, Bool.or_eq_false_iff] at hm
    obtain ⟨hnl, hnr⟩ := hm
    by_cases heq : x.k = y
    · subst heq
      simp only [Sb_delete_5.delete, Sf.delete, fuel_eq_succ, Sb_delete_5.del, Sf.del,
        Int.lt_irrefl, ite_false, sb_join_eq_sf]
      cases Sf.join l r <;> simp [sb_blacken_eq_sf]
    · have hnot : hasKey x.k (T c l y vy r) = false := by
        simp [hasKey, heq, hnl, hnr]
      obtain ⟨hs, hsf⟩ := del_absent_both x.k fuel (T c l y vy r) hnot hf
      simp [Sb_delete_5.delete, Sf.delete, hs, hsf, sb_blacken_eq_sf]

/-- **FS (RESTRICTED to library fuel bound)**: corollary under `2 * Sf.size x.t < fuel`. -/
theorem fix_soundness (x : Input) (hv : Valid x) (hm : member x = false)
    (hf : 2 * Sf.size x.t < fuel) :
    Sb_delete_5.delete x.k x.t = Sf.delete x.k x.t :=
  fix_soundness_height x hv hm
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (height_le_size x.t)) hf)

/-- Under `2 * Sf.size x.t < fuel`, every valid member changes output; together with
`fix_soundness`, `r = ¬member` is an exact pure-input footprint. -/
theorem footprint_exact (x : Input) (hv : Valid x) (hm : member x = true)
    (hf : 2 * Sf.size x.t < fuel) :
    Sb_delete_5.delete x.k x.t ≠ Sf.delete x.k x.t := by
  intro heq
  have hb := sb_prop_DeleteModel_fails hv hm
  have hfc := SpecSf.prop_DeleteModel_valid hv hf x.k
  simp only [SpecSb_delete_5.prop_DeleteModel, SpecSf.prop_DeleteModel, heq] at hb hfc
  cases hdel : Sf.delete x.k x.t with
  | none => simp [hdel, implies, show isRBT x.t = true from hv] at hfc
  | some t' =>
    simp only [hdel] at hb hfc
    rw [hb] at hfc
    simp at hfc

/-! ## Refutations without the fuel bound (symbolic RBT witnesses) -/

theorem two_pow_pos (n : Nat) : 1 ≤ (2 ^ n : Nat) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.pow_succ]; omega

/-- Perfect all-black binary tree of height `n` with keys `[lo, lo + 2^n - 1)`. -/
def fullBlack : Nat → Int → Tree
  | 0, _ => E
  | n + 1, lo =>
    let mid := lo + ((2 ^ n : Nat) : Int) - 1
    T B (fullBlack n lo) mid 0 (fullBlack n (mid + 1))

theorem mem_toList_fullBlack (n : Nat) :
    ∀ (lo : Int) (p : Int × Int), p ∈ toList (fullBlack n lo) →
      lo ≤ p.1 ∧ p.1 < lo + ((2 ^ n : Nat) : Int) - 1 := by
  induction n with
  | zero => intro lo p hp; simp [fullBlack, toList] at hp
  | succ n ih =>
    intro lo p hp
    have hpow := two_pow_pos n
    have hpow_succ : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      simp [Nat.pow_succ]; omega
    simp only [fullBlack, toList, List.append_assoc, List.singleton_append,
      List.mem_append, List.mem_cons] at hp
    rcases hp with hl | rfl | hr
    · have ⟨h1, h2⟩ := ih lo p hl
      omega
    · simp only; omega
    · have ⟨h1, h2⟩ := ih (lo + ((2 ^ n : Nat) : Int) - 1 + 1) p hr
      omega

theorem isBST_fullBlack (n : Nat) : ∀ lo : Int, isBST (fullBlack n lo) = true := by
  induction n with
  | zero => intro lo; rfl
  | succ n ih =>
    intro lo
    simp only [fullBlack]
    refine (isBST_T_iff ..).mpr ⟨ih lo, ih _, ?_, ?_⟩
    · intro p hp
      exact (mem_toList_fullBlack n lo p hp).2
    · intro p hp
      have := (mem_toList_fullBlack n _ p hp).1
      omega

theorem blackRoot_fullBlack (n : Nat) (lo : Int) : blackRoot (fullBlack n lo) = true := by
  cases n <;> rfl

theorem noRedRed_fullBlack (n : Nat) : ∀ lo : Int, noRedRed (fullBlack n lo) = true := by
  induction n with
  | zero => intro lo; rfl
  | succ n ih =>
    intro lo
    exact (noRedRed_T_B ..).mpr ⟨ih lo, ih _⟩

theorem cbh_fullBlack (n : Nat) :
    ∀ lo : Int, consistentBlackHeight (fullBlack n lo) = true ∧ bh (fullBlack n lo) = n := by
  induction n with
  | zero => intro lo; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro lo
    obtain ⟨hl, hbl⟩ := ih lo
    obtain ⟨hr, hbr⟩ := ih _
    exact ⟨(consistentBlackHeight_T_iff ..).mpr ⟨hl, hr, by omega⟩, by simp [fullBlack, bh, hbl]⟩

theorem isRBT_fullBlack (n : Nat) (lo : Int) : isRBT (fullBlack n lo) = true :=
  (isRBT_iff _).mpr ⟨isBST_fullBlack n lo, (cbh_fullBlack n lo).1, noRedRed_fullBlack n lo⟩

theorem fullBlack_succ (n : Nat) (lo : Int) :
    fullBlack (n + 1) lo =
      T B (fullBlack n lo) (lo + ((2 ^ n : Nat) : Int) - 1) 0
        (fullBlack n (lo + ((2 ^ n : Nat) : Int) - 1 + 1)) := rfl

theorem height_fullBlack (n : Nat) : ∀ lo : Int, height (fullBlack n lo) = n := by
  induction n with
  | zero => intro lo; rfl
  | succ n ih =>
    intro lo
    rw [fullBlack_succ]
    simp only [height, ih]
    omega

theorem hasKey_lo_fullBlack (n : Nat) : ∀ lo : Int, hasKey lo (fullBlack (n + 1) lo) = true := by
  induction n with
  | zero => intro lo; rw [fullBlack_succ]; simp [hasKey]
  | succ n ih =>
    intro lo
    rw [fullBlack_succ]
    simp only [hasKey, ih lo, Bool.or_true, Bool.true_or]

theorem sf_del_fullBlack_none (k : Nat) :
    ∀ (n : Nat) (lo : Int), k ≤ n → Sf.del lo (fullBlack (n + 1) lo) (2 * k) = none := by
  induction k with
  | zero => intro n lo _; rfl
  | succ k ih =>
    intro n lo hkn
    cases n with
    | zero => omega
    | succ m =>
      have hpow2 : (2 : Int) ≤ ((2 ^ (m + 1) : Nat) : Int) := by
        have hm := two_pow_pos m
        have : (2 ^ (m + 1) : Nat) = 2 ^ m * 2 := Nat.pow_succ 2 m
        omega
      have hlt : lo < lo + ((2 ^ (m + 1) : Nat) : Int) - 1 := by omega
      have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hstep, fullBlack_succ (m + 1) lo]
      simp only [Sf.del, hlt, ite_true]
      have hrec : Sf.del lo (fullBlack (m + 1) lo) (2 * k) = none := ih m lo (by omega)
      rw [fullBlack_succ m lo] at hrec ⊢
      simp only [Sf.delLeft, hrec, Bind.bind, Option.bind]

/-- Symbolic family refuting FC whenever `fuel = 2 * (n + 1)`. -/
theorem fc_refute_at (n : Nat) (hfuel : fuel = 2 * (n + 1)) :
    let w : Input := { t := fullBlack (n + 2) 0, k := 0 }
    Valid w ∧ member w = true ∧ ¬ Pf w := by
  refine ⟨isRBT_fullBlack (n + 2) 0, ?_, ?_⟩
  · rw [show fullBlack (n + 2) 0 = fullBlack ((n + 1) + 1) 0 from rfl, fullBlack_succ]
    simp only [member, hasKey_lo_fullBlack n 0, Bool.true_or]
  · intro ⟨_, hmodel⟩
    have hdel : Sf.del 0 (fullBlack (n + 2) 0) fuel = none := by
      rw [hfuel]
      exact sf_del_fullBlack_none (n + 1) (n + 1) 0 (Nat.le_refl _)
    have hnone : Sf.delete 0 (fullBlack (n + 2) 0) = none := by
      simp [Sf.delete, hdel]
    have hfail : SpecSf.prop_DeleteModel (fullBlack (n + 2) 0) 0 = some false := by
      simp [SpecSf.prop_DeleteModel, implies, isRBT_fullBlack (n + 2) 0, hnone]
    exact hmodel hfail

/-- Symbolic witness refuting FC without a fuel bound: height 50001 all-black RBT, key `0`. -/
def fcWitness : Input := { t := fullBlack 50001 0, k := 0 }

/-- **FC is REFUTED without a fuel bound**: `Sf.delete` exhausts `fuel = 100000` on `fcWitness`. -/
theorem fix_correctness_refuted_without_fuel :
    ∃ x : Input, Valid x ∧ member x = true ∧ ¬ Pf x :=
  ⟨fcWitness, fc_refute_at 49999 rfl⟩

/-- Valid RBT of black height `n` whose left child is `fullBlack (n - 1)` (height `n - 1`) and
whose rightmost spine alternates `B`/`R` (length `2 * n`), with all keys `≥ lo`. -/
def altRight : Nat → Int → Tree
  | 0, _ => E
  | n + 1, lo =>
    let k1 := lo + ((2 ^ n : Nat) : Int)
    let k2 := k1 + 1 + ((2 ^ n : Nat) : Int)
    T B (fullBlack n lo) k1 0 (T R (fullBlack n (k1 + 1)) k2 0 (altRight n (k2 + 1)))

theorem mem_toList_altRight_ge (n : Nat) :
    ∀ (lo : Int) (p : Int × Int), p ∈ toList (altRight n lo) → lo ≤ p.1 := by
  induction n with
  | zero => intro lo p hp; simp [altRight, toList] at hp
  | succ n ih =>
    intro lo p hp
    have hpow := two_pow_pos n
    simp only [altRight, toList, List.append_assoc, List.singleton_append,
      List.mem_append, List.mem_cons] at hp
    rcases hp with h | rfl | h | rfl | h
    · exact (mem_toList_fullBlack n lo p h).1
    · simp only; omega
    · have := (mem_toList_fullBlack n _ p h).1; omega
    · simp only; omega
    · have := ih _ p h; omega

theorem isBST_altRight (n : Nat) : ∀ lo : Int, isBST (altRight n lo) = true := by
  induction n with
  | zero => intro lo; rfl
  | succ n ih =>
    intro lo
    have hpow := two_pow_pos n
    simp only [altRight]
    have hright : isBST (T R (fullBlack n (lo + ((2 ^ n : Nat) : Int) + 1))
        (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int)) 0
        (altRight n (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int) + 1))) = true := by
      refine (isBST_T_iff ..).mpr ⟨isBST_fullBlack n _, ih _, ?_, ?_⟩
      · intro p hp
        have := (mem_toList_fullBlack n _ p hp).2
        omega
      · intro p hp
        have := mem_toList_altRight_ge n _ p hp
        omega
    refine (isBST_T_iff ..).mpr ⟨isBST_fullBlack n lo, hright, ?_, ?_⟩
    · intro p hp
      have := (mem_toList_fullBlack n lo p hp).2
      omega
    · intro p hp
      simp only [toList, List.append_assoc, List.singleton_append,
        List.mem_append, List.mem_cons] at hp
      rcases hp with h | rfl | h
      · have := (mem_toList_fullBlack n _ p h).1; omega
      · simp only; omega
      · have := mem_toList_altRight_ge n _ p h; omega

theorem blackRoot_altRight (n : Nat) (lo : Int) : blackRoot (altRight n lo) = true := by
  cases n <;> rfl

theorem noRedRed_altRight (n : Nat) : ∀ lo : Int, noRedRed (altRight n lo) = true := by
  induction n with
  | zero => intro lo; rfl
  | succ n ih =>
    intro lo
    simp only [altRight]
    refine (noRedRed_T_B ..).mpr ⟨noRedRed_fullBlack n lo, ?_⟩
    exact (noRedRed_T_R ..).mpr
      ⟨blackRoot_fullBlack n _, blackRoot_altRight n _, noRedRed_fullBlack n _, ih _⟩

theorem altRight_succ (n : Nat) (lo : Int) :
    altRight (n + 1) lo =
      T B (fullBlack n lo) (lo + ((2 ^ n : Nat) : Int)) 0
        (T R (fullBlack n (lo + ((2 ^ n : Nat) : Int) + 1))
          (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int)) 0
          (altRight n (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int) + 1))) := rfl

theorem cbh_altRight (n : Nat) :
    ∀ lo : Int, consistentBlackHeight (altRight n lo) = true ∧ bh (altRight n lo) = n := by
  induction n with
  | zero => intro lo; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro lo
    obtain ⟨hfl, hbfl⟩ := cbh_fullBlack n lo
    obtain ⟨hfm, hbfm⟩ := cbh_fullBlack n (lo + ((2 ^ n : Nat) : Int) + 1)
    obtain ⟨har, hbar⟩ := ih (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int) + 1)
    have htr : consistentBlackHeight (T R (fullBlack n (lo + ((2 ^ n : Nat) : Int) + 1))
        (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int)) 0
        (altRight n (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int) + 1))) = true :=
      (consistentBlackHeight_T_iff ..).mpr ⟨hfm, har, by omega⟩
    rw [altRight_succ]
    refine ⟨(consistentBlackHeight_T_iff ..).mpr ⟨hfl, htr, ?_⟩, ?_⟩
    · simp only [bh]; rw [hbfl, hbfm]
    · simp only [bh]; rw [hbfl]

theorem isRBT_altRight (n : Nat) (lo : Int) : isRBT (altRight n lo) = true :=
  (isRBT_iff _).mpr ⟨isBST_altRight n lo, (cbh_altRight n lo).1, noRedRed_altRight n lo⟩

theorem sb_delRight_none (x : Int) (dl : Tree) (dy dvy : Int) (dr : Tree) (f : Nat)
    (h : Sb_delete_5.del x dr f = none) :
    Sb_delete_5.delRight x dl dy dvy dr (f + 1) = none := by
  cases dr with
  | E => simp [Sb_delete_5.delRight, h]
  | T c _ _ _ _ => cases c <;> simp [Sb_delete_5.delRight, h]

theorem sb_del_altRight_none (n : Nat) :
    ∀ (lo x : Int), x < lo → Sb_delete_5.del x (altRight n lo) (4 * n) = none := by
  induction n with
  | zero => intro lo x _; rfl
  | succ n ih =>
    intro lo x hx
    have hpow := two_pow_pos n
    have hk1 : x < lo + ((2 ^ n : Nat) : Int) := by omega
    have hnk1 : ¬ (lo + ((2 ^ n : Nat) : Int) < x) := by omega
    have hk2 : x < lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int) := by omega
    have hnk2 : ¬ (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int) < x) := by omega
    have hrec : Sb_delete_5.del x
        (altRight n (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int) + 1)) (4 * n) = none :=
      ih _ x (by omega)
    have hdr2 : Sb_delete_5.delRight x (fullBlack n (lo + ((2 ^ n : Nat) : Int) + 1))
        (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int)) 0
        (altRight n (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int) + 1))
        (4 * n + 1) = none := sb_delRight_none x _ _ 0 _ (4 * n) hrec
    have hd2 : Sb_delete_5.del x
        (T R (fullBlack n (lo + ((2 ^ n : Nat) : Int) + 1))
          (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int)) 0
          (altRight n (lo + ((2 ^ n : Nat) : Int) + 1 + ((2 ^ n : Nat) : Int) + 1)))
        (4 * n + 2) = none := by
      simp only [Sb_delete_5.del, hnk2, hk2, ite_false, ite_true, hdr2]
    have hstep : 4 * (n + 1) = (4 * n + 3) + 1 := by omega
    rw [hstep, altRight_succ]
    simp only [Sb_delete_5.del, hnk1, hk1, ite_false, ite_true]
    exact sb_delRight_none x _ _ 0 _ (4 * n + 2) hd2

theorem member_eq_false_of_hasKey_false {x : Input} (h : hasKey x.k x.t = false) :
    member x = false := by
  cases ht : x.t with
  | E => simp [member, ht]
  | T c l y vy r =>
    rw [ht] at h
    simp only [hasKey, Bool.or_eq_false_iff] at h
    simp [member, ht, h.1.2, h.2]

/-- Symbolic family refuting FS whenever `fuel = 4 * (n + 2)`. -/
theorem fs_refute_at (n : Nat) (hfuel : fuel = 4 * (n + 2)) :
    let w : Input := { t := altRight (n + 2) 0, k := -1 }
    Valid w ∧ member w = false ∧ Sb_delete_5.delete w.k w.t ≠ Sf.delete w.k w.t := by
  refine ⟨isRBT_altRight (n + 2) 0, ?_, ?_⟩
  · apply member_eq_false_of_hasKey_false
    exact (hasKey_eq_false_iff (-1) _).mpr (fun p hp => by
      have := mem_toList_altRight_ge (n + 2) 0 p hp; omega)
  · have hsb_del : Sb_delete_5.del (-1) (altRight (n + 2) 0) fuel = none := by
      rw [hfuel]
      exact sb_del_altRight_none (n + 2) 0 (-1) (by omega)
    have hsb : Sb_delete_5.delete (-1) (altRight (n + 2) 0) = none := by
      simp [Sb_delete_5.delete, hsb_del]
    have hfuel2 : fuel = ((4 * n + 6) + 1) + 1 := by omega
    have hpow := two_pow_pos (n + 1)
    have hk1 : (-1 : Int) < 0 + ((2 ^ (n + 1) : Nat) : Int) := by omega
    have hnotl : hasKey (-1) (fullBlack (n + 1) 0) = false :=
      (hasKey_eq_false_iff (-1) _).mpr (fun p hp => by
        have := (mem_toList_fullBlack (n + 1) 0 p hp).1; omega)
    have hhf : 2 * height (fullBlack (n + 1) 0) < 4 * n + 6 := by
      rw [height_fullBlack]; omega
    have hsf_left : Sf.del (-1) (fullBlack (n + 1) 0) (4 * n + 6) =
        some (rd (fullBlack (n + 1) 0)) :=
      (del_absent_both (-1) (4 * n + 6) (fullBlack (n + 1) 0) hnotl hhf).2
    have hsf_del : ∃ t0, Sf.del (-1) (altRight (n + 2) 0) fuel = some t0 := by
      rw [hfuel2, show altRight (n + 2) 0 = altRight ((n + 1) + 1) 0 from rfl, altRight_succ]
      simp only [Sf.del, hk1, ite_true]
      rw [fullBlack_succ n 0] at hsf_left ⊢
      simp only [Sf.delLeft, hsf_left, rd, Bind.bind, Option.bind, Sf.balLeft]
      exact ⟨_, rfl⟩
    obtain ⟨t0, ht0⟩ := hsf_del
    have hsf : Sf.delete (-1) (altRight (n + 2) 0) = some (Sf.blacken t0) := by
      simp [Sf.delete, ht0]
    simp [hsb, hsf]

/-- Symbolic witness refuting FS without a fuel bound: black height 25000 RBT (`altRight 25000 0`),
absent key `-1`. `Sf` descends the length-25000 left spine and succeeds; `Sb` descends the
length-50000 alternating right spine and exhausts `fuel = 100000`. -/
def fsWitness : Input := { t := altRight 25000 0, k := -1 }

/-- **FS is REFUTED without a fuel bound**: on `fsWitness` (`Valid`, `member = false`),
`Sb_delete_5.delete` returns `none` while `Sf.delete` succeeds. -/
theorem fix_soundness_refuted_without_fuel :
    ∃ x : Input, Valid x ∧ member x = false ∧
      Sb_delete_5.delete x.k x.t ≠ Sf.delete x.k x.t :=
  ⟨fsWitness, fs_refute_at 24998 rfl⟩

end RBT.Claims.delete_5
