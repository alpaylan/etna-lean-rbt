import EtnaLean.RBT.Claims.no_balance_insert_2.Pred
import EtnaLean.RBT.Lib.Sf
/-!
# RBT/no_balance_insert_2: bug soundness, fix correctness and fix soundness

S = `insert x.k x.v x.t`. In `Sb_no_balance_insert_2.ins`, the right branch (`y < x`) constructs
`T rb a y vy (ins x vx b)` without calling `balance`, whereas `Sf.ins` calls `balance`.
b = `member` (`hitsRightRedSpine`): `k` is not in `t`, and along `k`'s BST search path in `t`
some black node steps right into a red child whose remaining search path to `E` is a
`leftRedChain`.

All three claims (BS, FC, FS) are proved as stated, and `¬ member` is an exact footprint on valid
inputs (`fix_changes_output`). Neither BS nor FS uses any `Sf` correctness theorem from
`EtnaLean.RBT.Lib.Sf` — only `noRedRed x.t = true` from `Valid x` (via `SpecLib.isRBT_iff`).
-/

namespace RBT.Claims.no_balance_insert_2
open RBT Color Tree RBT.SpecLib Etna

/-! ## Shared helpers: `Sb` vs `Sf` definitions, `hasRootRR`, and `leftRedChain` -/

theorem sb_blacken_eq (t : Tree) :
    Sb_no_balance_insert_2.blacken t = Sf.blacken t := by
  cases t <;> rfl

theorem sb_balance_eq (c : Color) (l : Tree) (k v : Int) (r : Tree) :
    Sb_no_balance_insert_2.balance c l k v r = Sf.balance c l k v r := by
  unfold Sb_no_balance_insert_2.balance Sf.balance
  rfl

/-- Red root with at least one red child (the exact shape `balance B` rotates). -/
def hasRootRR : Tree → Bool
  | T R (T R _ _ _ _) _ _ _ => true
  | T R _ _ _ (T R _ _ _ _) => true
  | _ => false

theorem hasRootRR_eq_false_of_noRedRed {t : Tree} (h : noRedRed t = true) :
    hasRootRR t = false := by
  cases t with
  | E => rfl
  | T c l k v r =>
    cases c with
    | B => rfl
    | R =>
      obtain ⟨hbl, hbr, _, _⟩ := (noRedRed_T_R l k v r).mp h
      cases l with
      | E =>
        cases r with
        | E => rfl
        | T cr _ _ _ _ => cases cr <;> simp_all [blackRoot, hasRootRR]
      | T cl _ _ _ _ =>
        cases cl with
        | R => simp [blackRoot] at hbl
        | B =>
          cases r with
          | E => rfl
          | T cr _ _ _ _ => cases cr <;> simp_all [blackRoot, hasRootRR]

theorem hasRootRR_T_R_left {a : Tree} {k v : Int} {b : Tree} (hb : blackRoot b = true) :
    hasRootRR (T R a k v b) = true ↔ colorOf a = R := by
  cases a with
  | E =>
    cases b with
    | E => simp [hasRootRR, colorOf]
    | T cb _ _ _ _ => cases cb <;> simp_all [blackRoot, hasRootRR, colorOf]
  | T ca _ _ _ _ =>
    cases ca with
    | R => simp [hasRootRR, colorOf]
    | B =>
      cases b with
      | E => simp [hasRootRR, colorOf]
      | T cb _ _ _ _ => cases cb <;> simp_all [blackRoot, hasRootRR, colorOf]

theorem hasRootRR_T_R_right {a : Tree} {k v : Int} {b : Tree} (ha : blackRoot a = true) :
    hasRootRR (T R a k v b) = true ↔ colorOf b = R := by
  cases a with
  | E =>
    cases b with
    | E => simp [hasRootRR, colorOf]
    | T cb _ _ _ _ => cases cb <;> simp [hasRootRR, colorOf]
  | T ca _ _ _ _ =>
    cases ca with
    | R => simp [blackRoot] at ha
    | B =>
      cases b with
      | E => simp [hasRootRR, colorOf]
      | T cb _ _ _ _ => cases cb <;> simp [hasRootRR, colorOf]

theorem hasRootRR_T_R_of_blackRoot {a : Tree} {k v : Int} {b : Tree}
    (ha : blackRoot a = true) (hb : blackRoot b = true) :
    hasRootRR (T R a k v b) = false := by
  have h := (hasRootRR_T_R_left (a := a) (k := k) (v := v) hb)
  have hca : colorOf a = B := (blackRoot_iff_colorOf a).mp ha
  cases hrr : hasRootRR (T R a k v b) with
  | false => rfl
  | true =>
    have := h.mp hrr
    rw [hca] at this
    cases this

theorem balance_R (l : Tree) (k v : Int) (r : Tree) :
    Sf.balance R l k v r = T R l k v r := rfl

theorem balance_eq_T_of_not_hasRootRR {c : Color} {l : Tree} {k v : Int} {r : Tree}
    (hl : hasRootRR l = false) (hr : hasRootRR r = false) :
    Sf.balance c l k v r = T c l k v r := by
  unfold Sf.balance
  split
  · simp [hasRootRR] at hl
  · simp [hasRootRR] at hl
  · simp [hasRootRR] at hr
  · simp [hasRootRR] at hr
  · rfl

theorem hasRootRR_balance_B (l : Tree) (k v : Int) (r : Tree) :
    hasRootRR (Sf.balance B l k v r) = false := by
  unfold Sf.balance
  split <;> rfl

theorem colorOf_balance_B_iff {l : Tree} {k v : Int} {r : Tree}
    (hr : hasRootRR r = false) :
    colorOf (Sf.balance B l k v r) = R ↔ hasRootRR l = true := by
  unfold Sf.balance
  split
  · simp [colorOf, hasRootRR]
  · simp [colorOf, hasRootRR]
  · simp [hasRootRR] at hr
  · simp [hasRootRR] at hr
  · next tl _ _ _ _ _ _ _ _ h1 h2 _ _ =>
    simp only [colorOf, reduceCtorEq, false_iff]
    cases tl with
    | E => simp [hasRootRR]
    | T cl l1 lk lv l2 =>
      cases cl with
      | B => simp [hasRootRR]
      | R =>
        cases l1 with
        | E =>
          cases l2 with
          | E => simp [hasRootRR]
          | T c2 a x vx b =>
            cases c2 with
            | B => simp [hasRootRR]
            | R => exact absurd rfl (h2 E lk lv a x vx b rfl)
        | T c1 a x vx b =>
          cases c1 with
          | R => exact absurd rfl (h1 a x vx b lk lv l2 rfl)
          | B =>
            cases l2 with
            | E => simp [hasRootRR]
            | T c2 c z vz d =>
              cases c2 with
              | B => simp [hasRootRR]
              | R => exact absurd rfl (h2 (T B a x vx b) lk lv c z vz d rfl)

/-- Inserting with `Sb.ins` into a black-rooted tree never creates a root red-red edge. -/
theorem hasRootRR_sb_ins_of_blackRoot (k v : Int) {t : Tree} (hb : blackRoot t = true) :
    hasRootRR (Sb_no_balance_insert_2.ins k v t) = false := by
  cases t with
  | E => rfl
  | T c l y vy r =>
    cases c with
    | R => simp [blackRoot] at hb
    | B =>
      simp only [Sb_no_balance_insert_2.ins, sb_balance_eq]
      split
      · exact hasRootRR_balance_B _ y vy r
      · split <;> rfl

/-- On a black-rooted subtree with `noRedRed`, `leftRedChain k t = true` holds iff `Sb.ins k v t`
returns a red-rooted tree. -/
theorem leftRedChain_iff (k v : Int) :
    ∀ {t : Tree}, blackRoot t = true → noRedRed t = true →
      (leftRedChain k t = true ↔ colorOf (Sb_no_balance_insert_2.ins k v t) = R)
  | E, _, _ => by simp [leftRedChain, Sb_no_balance_insert_2.ins, colorOf]
  | T R _ _ _ _, hb, _ => by simp [blackRoot] at hb
  | T B E y vy r, _, hc => by
    obtain ⟨_, hcr⟩ := (noRedRed_T_B E y vy r).mp hc
    rw [Sb_no_balance_insert_2.ins]
    simp only [leftRedChain, Bool.false_eq_true, false_iff, sb_balance_eq]
    split
    · rw [colorOf_balance_B_iff (hasRootRR_eq_false_of_noRedRed hcr)]
      simp [Sb_no_balance_insert_2.ins, hasRootRR]
    · split <;> simp [colorOf]
  | T B (T B l1 ly lvy l2) y vy r, _, hc => by
    obtain ⟨_, hcr⟩ := (noRedRed_T_B (T B l1 ly lvy l2) y vy r).mp hc
    rw [Sb_no_balance_insert_2.ins]
    simp only [leftRedChain, Bool.false_eq_true, false_iff, sb_balance_eq]
    split
    · rw [colorOf_balance_B_iff (hasRootRR_eq_false_of_noRedRed hcr)]
      rw [hasRootRR_sb_ins_of_blackRoot k v (t := T B l1 ly lvy l2) rfl]
      decide
    · split <;> simp [colorOf]
  | T B (T R rl ry rvy rr) y vy r, _, hc => by
    obtain ⟨hcl, hcr⟩ := (noRedRed_T_B (T R rl ry rvy rr) y vy r).mp hc
    obtain ⟨hbrl, hbrr, hcrl, hcrr⟩ := (noRedRed_T_R rl ry rvy rr).mp hcl
    rw [Sb_no_balance_insert_2.ins]
    simp only [leftRedChain, sb_balance_eq]
    by_cases hlt : k < y
    · simp only [hlt, ite_true, colorOf_balance_B_iff (hasRootRR_eq_false_of_noRedRed hcr)]
      rw [Sb_no_balance_insert_2.ins]
      by_cases hlt2 : k < ry
      · simp only [hlt2, ite_true, sb_balance_eq, balance_R, hasRootRR_T_R_left hbrr]
        exact leftRedChain_iff k v hbrl hcrl
      · by_cases hgt2 : ry < k
        · simp only [hlt2, hgt2, ite_false, ite_true, hasRootRR_T_R_right hbrl]
          exact leftRedChain_iff k v hbrr hcrr
        · simp only [hlt2, hgt2, ite_false, hasRootRR_T_R_of_blackRoot hbrl hbrr]
    · simp only [hlt, ite_false]
      split <;> simp [colorOf]

theorem hitsRightRedSpine_T_B_of_blackRoot (k : Int) (l : Tree) (y vy : Int) {r : Tree}
    (hbr : blackRoot r = true) :
    hitsRightRedSpine k (T B l y vy r) =
      if k < y then hitsRightRedSpine k l
      else if y < k then hitsRightRedSpine k r
      else false := by
  cases r with
  | E => rfl
  | T cr _ _ _ _ =>
    cases cr with
    | B => rfl
    | R => simp [blackRoot] at hbr

/-! ## Bug soundness -/

/-- A black node whose right child has a root red-red edge, anywhere in the tree.
`Sb` never repairs this violation, and neither `balance` on the left nor `blacken` removes it. -/
def Bad : Tree → Prop
  | E => False
  | T c a _ _ b => (c = B ∧ hasRootRR b = true) ∨ Bad a ∨ Bad b

theorem not_noRedRed_of_Bad {t : Tree} (h : Bad t) : noRedRed t = false := by
  induction t with
  | E => exact False.elim h
  | T c a y vy b iha ihb =>
    apply Bool.eq_false_iff.mpr
    intro hc
    obtain ⟨ha, hb, _⟩ := (noRedRed_T_iff c a y vy b).mp hc
    rcases h with ⟨_, hrr⟩ | hba | hbb
    · rw [hasRootRR_eq_false_of_noRedRed hb] at hrr
      cases hrr
    · rw [iha hba] at ha; cases ha
    · rw [ihb hbb] at hb; cases hb

theorem Bad_blacken {t : Tree} (h : Bad t) : Bad (Sb_no_balance_insert_2.blacken t) := by
  cases t with
  | E => exact h
  | T c a y vy b =>
    rcases h with ⟨_, hrr⟩ | hba | hbb
    · exact Or.inl ⟨rfl, hrr⟩
    · exact Or.inr (Or.inl hba)
    · exact Or.inr (Or.inr hbb)

theorem Bad_balance_left {c : Color} {l : Tree} {k v : Int} {r : Tree} (h : Bad l) :
    Bad (Sf.balance c l k v r) := by
  unfold Sf.balance
  split
  · rcases h with ⟨hc, _⟩ | h1 | h2
    · cases hc
    · rcases h1 with ⟨hc, _⟩ | ha | hb
      · cases hc
      · exact Or.inr (Or.inl (Or.inr (Or.inl ha)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr hb)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  · rcases h with ⟨hc, _⟩ | h1 | h2
    · cases hc
    · exact Or.inr (Or.inl (Or.inr (Or.inl h1)))
    · rcases h2 with ⟨hc, _⟩ | hb | hc'
      · cases hc
      · exact Or.inr (Or.inl (Or.inr (Or.inr hb)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hc')))
  · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inl h)

theorem Bad_sb_ins {k v : Int} {t : Tree} (hc : noRedRed t = true)
    (hm : hitsRightRedSpine k t = true) :
    Bad (Sb_no_balance_insert_2.ins k v t) := by
  induction t with
  | E => simp [hitsRightRedSpine] at hm
  | T c l y vy r ihl ihr =>
    obtain ⟨hcl, hcr, _⟩ := (noRedRed_T_iff c l y vy r).mp hc
    cases c with
    | R =>
      simp only [hitsRightRedSpine] at hm
      simp only [Sb_no_balance_insert_2.ins, sb_balance_eq]
      by_cases hlt : k < y
      · simp only [hlt, ite_true] at hm ⊢
        exact Bad_balance_left (ihl hcl hm)
      · by_cases hgt : y < k
        · simp only [hlt, hgt, ite_false, ite_true] at hm ⊢
          exact Or.inr (Or.inr (ihr hcr hm))
        · simp [hlt, hgt] at hm
    | B =>
      by_cases hbr : blackRoot r = true
      · rw [hitsRightRedSpine_T_B_of_blackRoot k l y vy hbr] at hm
        rw [Sb_no_balance_insert_2.ins]
        simp only [sb_balance_eq]
        by_cases hlt : k < y
        · simp only [hlt, ite_true] at hm ⊢
          exact Bad_balance_left (ihl hcl hm)
        · by_cases hgt : y < k
          · simp only [hlt, hgt, ite_false, ite_true] at hm ⊢
            exact Or.inr (Or.inr (ihr hcr hm))
          · simp [hlt, hgt] at hm
      · cases r with
        | E => simp [blackRoot] at hbr
        | T cr rl ry rvy rr =>
          cases cr with
          | B => simp [blackRoot] at hbr
          | R =>
            obtain ⟨hbrl, hbrr, hcrl, hcrr⟩ := (noRedRed_T_R rl ry rvy rr).mp hcr
            rw [hitsRightRedSpine] at hm
            rw [Sb_no_balance_insert_2.ins]
            simp only [sb_balance_eq]
            by_cases hlt : k < y
            · simp only [hlt, ite_true] at hm ⊢
              exact Bad_balance_left (ihl hcl hm)
            · by_cases hgt : y < k
              · simp only [hlt, hgt, ite_false, ite_true] at hm ⊢
                by_cases hlt2 : k < ry
                · simp only [hlt2, ite_true, Bool.or_eq_true] at hm
                  rcases hm with hchain | hdeep
                  · refine Or.inl ⟨rfl, ?_⟩
                    rw [Sb_no_balance_insert_2.ins]
                    simp only [hlt2, ite_true, sb_balance_eq, balance_R, hasRootRR_T_R_left hbrr]
                    exact (leftRedChain_iff k v hbrl hcrl).mp hchain
                  · refine Or.inr (Or.inr (ihr hcr ?_))
                    simp [hitsRightRedSpine, hlt2, hdeep]
                · by_cases hgt2 : ry < k
                  · simp only [hlt2, hgt2, ite_false, ite_true, Bool.or_eq_true] at hm
                    rcases hm with hchain | hdeep
                    · refine Or.inl ⟨rfl, ?_⟩
                      rw [Sb_no_balance_insert_2.ins]
                      simp only [hlt2, hgt2, ite_false, ite_true, hasRootRR_T_R_right hbrl]
                      exact (leftRedChain_iff k v hbrr hcrr).mp hchain
                    · refine Or.inr (Or.inr (ihr hcr ?_))
                      simp [hitsRightRedSpine, hlt2, hgt2, hdeep]
                  · simp [hlt2, hgt2] at hm
              · simp [hlt, hgt] at hm

/-- **BS**: on a valid RBT satisfying `member`, `Sb_no_balance_insert_2.insert` leaves an
unrepaired red-red violation, so `InsertValid` fails. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  have hc : noRedRed x.t = true := ((isRBT_iff x.t).mp hv).2.2
  have hbad : Bad (Sb_no_balance_insert_2.insert x.k x.v x.t) :=
    Bad_blacken (Bad_sb_ins hc hm)
  have hnr : noRedRed (Sb_no_balance_insert_2.insert x.k x.v x.t) = false :=
    not_noRedRed_of_Bad hbad
  intro hp
  apply hp
  simp only [SpecSb_no_balance_insert_2.prop_InsertValid, implies, show isRBT x.t = true from hv,
    ite_true]
  simp [isRBT, hnr]

/-! ## Fix correctness -/

/-- **FC**: `InsertValid` holds on the correct code `Sf` at every valid input. -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true) : Pf x := by
  simp only [Pf, Holds, SpecSf.prop_InsertValid_valid hv]
  decide

/-! ## Fix soundness and exact footprint -/

theorem sb_ins_eq_sf_ins {k v : Int} {t : Tree} (hc : noRedRed t = true)
    (hm : hitsRightRedSpine k t = false) :
    Sb_no_balance_insert_2.ins k v t = Sf.ins k v t := by
  induction t with
  | E => rfl
  | T c l y vy r ihl ihr =>
    obtain ⟨hcl, hcr, _⟩ := (noRedRed_T_iff c l y vy r).mp hc
    cases c with
    | R =>
      rw [hitsRightRedSpine] at hm
      rw [Sb_no_balance_insert_2.ins, Sf.ins]
      simp only [sb_balance_eq]
      by_cases hlt : k < y
      · simp only [hlt, ite_true] at hm ⊢
        rw [ihl hcl hm]
      · by_cases hgt : y < k
        · simp only [hlt, hgt, ite_false, ite_true] at hm ⊢
          rw [ihr hcr hm, balance_R]
        · simp [hlt, hgt]
    | B =>
      by_cases hbr : blackRoot r = true
      · rw [hitsRightRedSpine_T_B_of_blackRoot k l y vy hbr] at hm
        rw [Sb_no_balance_insert_2.ins, Sf.ins]
        simp only [sb_balance_eq]
        by_cases hlt : k < y
        · simp only [hlt, ite_true] at hm ⊢
          rw [ihl hcl hm]
        · by_cases hgt : y < k
          · simp only [hlt, hgt, ite_false, ite_true] at hm ⊢
            rw [← ihr hcr hm]
            exact (balance_eq_T_of_not_hasRootRR (hasRootRR_eq_false_of_noRedRed hcl)
              (hasRootRR_sb_ins_of_blackRoot k v hbr)).symm
          · simp [hlt, hgt]
      · cases r with
        | E => simp [blackRoot] at hbr
        | T cr rl ry rvy rr =>
          cases cr with
          | B => simp [blackRoot] at hbr
          | R =>
            obtain ⟨hbrl, hbrr, hcrl, hcrr⟩ := (noRedRed_T_R rl ry rvy rr).mp hcr
            rw [hitsRightRedSpine] at hm
            rw [Sb_no_balance_insert_2.ins, Sf.ins]
            simp only [sb_balance_eq]
            by_cases hlt : k < y
            · simp only [hlt, ite_true] at hm ⊢
              rw [ihl hcl hm]
            · by_cases hgt : y < k
              · simp only [hlt, hgt, ite_false, ite_true] at hm ⊢
                by_cases hlt2 : k < ry
                · simp only [hlt2, ite_true, Bool.or_eq_false_iff] at hm
                  obtain ⟨hchain, hdeep⟩ := hm
                  have hr_eq : Sb_no_balance_insert_2.ins k v (T R rl ry rvy rr) =
                      Sf.ins k v (T R rl ry rvy rr) :=
                    ihr hcr (by simp [hitsRightRedSpine, hlt2, hdeep])
                  rw [← hr_eq]
                  refine (balance_eq_T_of_not_hasRootRR (hasRootRR_eq_false_of_noRedRed hcl) ?_).symm
                  apply Bool.eq_false_iff.mpr
                  intro hrr
                  rw [Sb_no_balance_insert_2.ins] at hrr
                  simp only [hlt2, ite_true, sb_balance_eq, balance_R,
                    hasRootRR_T_R_left hbrr] at hrr
                  rw [(leftRedChain_iff k v hbrl hcrl).mpr hrr] at hchain
                  cases hchain
                · by_cases hgt2 : ry < k
                  · simp only [hlt2, hgt2, ite_false, ite_true, Bool.or_eq_false_iff] at hm
                    obtain ⟨hchain, hdeep⟩ := hm
                    have hr_eq : Sb_no_balance_insert_2.ins k v (T R rl ry rvy rr) =
                        Sf.ins k v (T R rl ry rvy rr) :=
                      ihr hcr (by simp [hitsRightRedSpine, hlt2, hgt2, hdeep])
                    rw [← hr_eq]
                    refine (balance_eq_T_of_not_hasRootRR (hasRootRR_eq_false_of_noRedRed hcl) ?_).symm
                    apply Bool.eq_false_iff.mpr
                    intro hrr
                    rw [Sb_no_balance_insert_2.ins] at hrr
                    simp only [hlt2, hgt2, ite_false, ite_true,
                      hasRootRR_T_R_right hbrl] at hrr
                    rw [(leftRedChain_iff k v hbrr hcrr).mpr hrr] at hchain
                    cases hchain
                  · have hr_eq : Sb_no_balance_insert_2.ins k v (T R rl ry rvy rr) =
                        Sf.ins k v (T R rl ry rvy rr) := by
                      simp [Sb_no_balance_insert_2.ins, Sf.ins, hlt2, hgt2]
                    rw [← hr_eq]
                    refine (balance_eq_T_of_not_hasRootRR (hasRootRR_eq_false_of_noRedRed hcl) ?_).symm
                    rw [Sb_no_balance_insert_2.ins]
                    simp [hlt2, hgt2, hasRootRR_T_R_of_blackRoot hbrl hbrr]
              · simp [hlt, hgt]

/-- **FS**: on a valid RBT with `member x = false`, the buggy and correct `insert` return the
exact same tree. -/
theorem fix_soundness (x : Input) (hv : Valid x) (hm : member x = false) :
    Sb_no_balance_insert_2.insert x.k x.v x.t = Sf.insert x.k x.v x.t := by
  have hc : noRedRed x.t = true := ((isRBT_iff x.t).mp hv).2.2
  simp only [Sb_no_balance_insert_2.insert, Sf.insert, sb_blacken_eq]
  exact congrArg Sf.blacken (sb_ins_eq_sf_ins hc hm)

/-- Exact footprint: on a valid RBT with `member x = true`, the buggy and correct `insert`
produce distinct trees. Combined with `fix_soundness`, `r = ¬ member` is an exact footprint of
the fix. -/
theorem fix_changes_output (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_no_balance_insert_2.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t := by
  intro heq
  have hnb : ¬ P x := bug_soundness x hv hm
  have hpf : Pf x := fix_correctness x hv hm
  apply hnb
  simpa [P, Pf, SpecSb_no_balance_insert_2.prop_InsertValid, SpecSf.prop_InsertValid, heq] using hpf

end RBT.Claims.no_balance_insert_2
