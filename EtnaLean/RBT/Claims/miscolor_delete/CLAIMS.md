# RBT/miscolor_delete claims
b: `x.t` has a black root with at least one red child, and one of the following holds:
(1) both children of the root are red (any key `x.k`);
(2) one child of the root is a single red leaf and the other is `E`, and `x.k` is not in `x.t`;
(3) one child of the root is red (`T R ll _ _ lr` on the left, or `T R rl _ _ rr` on the right) and the other is a black node (`T B ...`), and:
  - if `x.k` goes into the red child, the BST search for `x.k` inside that child either misses (`E`) or encounters a red node in `x.k`'s static neighborhood (as a strict descendant on the search path, as a sibling or sibling's child along that path, or on/immediately adjacent to the inner spines below `x.k`);
  - if `x.k` goes into the black child, either the outer child of the red sibling (`ll` or `rr`) has a red child, or the BST search for `x.k` inside the black child misses or encounters a red node in `x.k`'s static neighborhood;
  - if `x.k` equals the root key, there is a red node on or immediately adjacent to the right spine of the left inner subtree (`lr`, or `l` when the right child is red) or the left spine of the right inner subtree (`r`, or `rl` when the right child is red).

S = `delete x.k x.t`. `Sb_miscolor_delete.delete` returns `del x.k x.t fuel` directly, omitting the final `blacken` of `Sf.delete` (`fuel = 100000`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` | Unconditional (no fuel bound needed). Whenever `del x.k x.t fuel = none`, `prop_DeleteValid` evaluates to `some false`; whenever `del x.k x.t fuel = some t'`, `hasRedRedRoot_del` proves `hasRedRedRoot t' = member x = true`, so `noRedRed t' = false` and `DeleteValid` fails. |
| FC | RESTRICTED (`2 * Sf.size x.t < fuel`); REFUTED without it | `fix_correctness`; `fix_correctness_refuted_without_fuel` | Under `2 * Sf.size x.t < fuel`, immediate from `RBT.SpecSf.prop_DeleteValid_valid`. Without the fuel bound, refuted by the symbolic valid RBT `fcWitness = fcInput (fuel / 2)` (black root with two red children over four complete all-black subtrees `fullBlack (fuel / 2)` of black height 50,000, searching for `k = -1`): `Valid fcWitness` and `member fcWitness = true`, while `Sf.del` exhausts `fuel = 100000` and returns `none`, falsifying `Pf`. |
| FS | REFUTED | `fix_soundness_refuted` | Smallest witness `fsWitness = { t := T B E 0 0 E, k := 1 }` (1 node; 0 nodes gives `Sb = some E = Sf`), checked by `decide`. Valid and `member = false`, while `Sb = some (T R E 0 0 E) ≠ some (T B E 0 0 E) = Sf`. |
| FS quantified: refinement | PROVED | `fix_refinement` | `Sf.delete x.k x.t = (Sb_miscolor_delete.delete x.k x.t).map Sf.blacken` (unconditional, holds for all inputs). |
| FS quantified: projection `α` | PROVED | `fix_soundness_alpha`, factoring lemma `POut_congr_alpha` (with `P_iff_POut`, `Pf_iff_POut`), corollary `fix_soundness_P` | Unconditional (no fuel bound). `alpha(none) = none`, `alpha(some t') = some (toList t', isRBT t')`. Factoring: `P x ↔ POut x.t (Sb x)`, `Pf x ↔ POut x.t (Sf x)`, and `alpha o1 = alpha o2 → (POut t o1 ↔ POut t o2)`. On valid non-members, `hasRedRedRoot t' = false` gives `noRedRed (blacken t') = noRedRed t'` directly, so `alpha (Sb x) = alpha (Sf x)` and `P x ↔ Pf x` without invoking `Sf` correctness. |
| FS quantified: exact footprint `r` (pure input condition) | Soundness PROVED (unconditional); exactness RESTRICTED (`2 * Sf.size x.t < fuel`), REFUTED without it | `footprint_sound`, `footprint_exact`, `footprint_exact_refuted_without_fuel`; `not_footprint_of_member`, `not_footprint_not_member`, `collateral_passes_P` | `footprint x = !missOrRedAlongPath x.k x.t` — a **pure input condition** (inspects only node colors along `k`'s static BST search path, sibling/nephew neighborhood, and inner spines; never calls `del`/`balLeft`/`balRight`/`_join`/`balance`). `isRed_del` shows `isRed t' = missOrRedAlongPath x.k x.t`, so `blacken t' = t' ↔ footprint x = true`. Without fuel, exactness is refuted by `fcWitness` (both return `none`). Footprint vs `b`: `b ⊆ ¬r` (`not_footprint_of_member`, holds for all inputs), `¬r ⊄ b` (`not_footprint_not_member`, witness `fsWitness`), and `¬r \ b` is **100% collateral root-color change, 0% predicate incompleteness** (`collateral_passes_P`: every valid non-member in `¬r \ b` within fuel satisfies both `P` and `Pf`, returning a red-rooted valid RBT that `Sf` blackens). |

effort: BS 923 lines (87-line `Sb`/`Sf` bridge + 820-line `isRed`/`hasRedRedRoot` core + 16-line `bug_soundness`), FS (+ quant) 207 lines incremental on top of the shared core (12-line FS refutation + 6-line refinement + 39-line projection/factoring + 150-line exact footprint & decomposition; FC + symbolic fuel refutation adds 205 lines; total `Claims.lean` 1,357 lines); BS/FS uses Sf correctness? BS: no (only `SpecLib` / `Lib/Tree.lean`); FS refutation, refinement, projection `α`, and `footprint_sound`: no (only `SpecLib` plus trivial `Sf.toList_blacken`/`Sf.isBST_blacken`); `footprint_exact` uses `Sf.del_inv` (solely for totality under fuel) and `collateral_passes_P` uses `SpecSf.prop_DeleteValid_valid`.

axioms:
```
'RBT.Claims.miscolor_delete.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_delete.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_delete.fix_correctness_refuted_without_fuel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RBT.Claims.miscolor_delete.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_delete.fix_refinement' depends on axioms: [propext, Quot.sound]
'RBT.Claims.miscolor_delete.P_iff_POut' depends on axioms: [propext]
'RBT.Claims.miscolor_delete.Pf_iff_POut' depends on axioms: [propext]
'RBT.Claims.miscolor_delete.POut_congr_alpha' depends on axioms: [propext]
'RBT.Claims.miscolor_delete.fix_soundness_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_delete.fix_soundness_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_delete.footprint_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_delete.footprint_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_delete.footprint_exact_refuted_without_fuel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RBT.Claims.miscolor_delete.not_footprint_of_member' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_delete.not_footprint_not_member' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_delete.collateral_passes_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- **Unfolding `Sf.join` at `fuel = 100000`.** Passing both `fuel` and `Sf._join` to `simp` loops down from `100000` and hits `maxRecDepth`; proving 1-step definitional unfolding lemmas (`Sf_join_R_R`, `Sf_join_R_B`, `Sf_join_B_R`, `Sf_join_E_left`, `Sf_join_E_right`) keeps `hasRedRedRoot_del` fast and clean.
- **Avoiding kernel reduction of `2 ^ 50000` in the FC fuel-exhaustion witness.** Defining the witness parametrically (`fcInput (n : Nat)`) and proving `fcInput_valid`, `fcInput_del_none`, and `not_Pf_of_del_none` for abstract `n` and `x` prevents Lean's kernel from ever WHNF-reducing `fullBlack (fuel / 2)`.
- **Surprise simplifications.** Formulating `isRed_join`, `isRed_del`, and `hasRedRedRoot_del` conditionally on `= some t'` (rather than proving totality first) made BS, `fix_soundness_alpha`, `fix_soundness_P`, and `footprint_sound` hold **unconditionally** (no fuel hypothesis) and with **zero dependence on `Lib/Sf.lean` correctness theorems**. In particular, `balRight`/`balLeft` Case 3's `balance` call only needed `noRedRed` on the inner sibling subtree `b` (`isRed_balance_B_{left,right}_of_noRedRed`), and `!missOrRedAlongPath x.k x.t` from `Pred.lean` turned out to be the exact pure-input footprint of `miscolor_delete`.
