# RBT/miscolor_balRight claims
b: Deleting `k` from `t` follows a BST search path that at some node steps right past a red left child (whose right child is black) into a black right subtree `r` containing `k` such that (1) every node on the search path from `r` down to `k` is black, (2) every sibling off that path inside `r` is a black node with black-or-empty children, and (3) at the node holding `k`, the right spine of its left subtree and the left spine of its right subtree consist solely of black nodes whose outer children are black-or-empty.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `RBT.Claims.miscolor_balRight.bug_soundness` | Holds unconditionally (no fuel bound): if `Sb.del` runs out of fuel, `prop_DeleteValid` returns `some false`; if `Sb.del` returns `some o`, `sb_del_hits_bad` proves `blackRoot o = false ∧ consistentBlackHeight o = false` (at the triggering `balRight` branch 3, `balance B a x vx b = T B a x vx b` has `bh a = bh b + 1`, and the red-root bad-height pair propagates unchanged through `delLeft`/`delRight`/`balLeft`/`balRight` and final `blacken`). |
| FC | RESTRICTED (`2 * Sf.size x.t < fuel`); REFUTED without it | `RBT.Claims.miscolor_balRight.fix_correctness`; `RBT.Claims.miscolor_balRight.fix_correctness_refuted_without_fuel` | Under `2 * Sf.size x.t < fuel`, directly from `RBT.SpecSf.prop_DeleteValid_valid` (`member` is unused). Without a fuel bound, `fcWitness = fcInput (fuel / 2)` (a valid RBT of height `50002` built from `completeBlack` of black height `50000`, proved symbolically without reducing `2^50000`) is a valid member where `Sf.del` exhausts `fuel = 100000` (2 units per level) and returns `none`, making `prop_DeleteValid = some false`. |
| FS | PROVED | `RBT.Claims.miscolor_balRight.fix_soundness` | Holds unconditionally (no fuel bound): `blackRoot_del_iff` proves that on any non-empty black subtree with `consistentBlackHeight = true`, `Sf.del` returns a black-or-empty root iff `blackDeficitPath` holds; hence off `hitsRedLeftSibling`, `balRight` branch 3 is never entered, so `Sb.del = Sf.del` and `Sb.delete = Sf.delete`. |
| FS quantified (if FS is refuted) | not needed (FS PROVED) | `RBT.Claims.miscolor_balRight.fix_changes_output` (extra) | FS holds as stated (equality of outputs). In addition, under `2 * Sf.size x.t < fuel`, `Valid x → member x = true → Sb x ≠ Sf x`, so `r = ¬member` is an exact footprint within the fuel bound (without the fuel bound, `fcWitness` has `member = true` and `Sb = Sf = none`). |

effort: BS 205 lines (+ 360 shared bridge/`blackRoot` lines + 66 `sb_del_eq_sf_del` lines), FS 79 lines (+ 360 shared bridge/`blackRoot` lines; 644 lines total for BS+FS; FC restricted 10 lines, `fix_changes_output` 11 lines, unconditional FC refutation 217 lines); BS/FS uses Sf correctness? no (uses only `EtnaLean.RBT.Lib.Tree` invariant decomposition lemmas `isRBT_iff`, `consistentBlackHeight_T_iff`, `noRedRed_T_iff`, `noRedRed_T_R`, `noRedRed_T_B`, and `bh`; `RBT.Lib.Sf` is used only for `fix_correctness`).

axioms:
```
'RBT.Claims.miscolor_balRight.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_balRight.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_balRight.fix_correctness_refuted_without_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_balRight.fix_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_balRight.fix_changes_output' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- **Exact `blackRoot` characterization (`blackRoot_join_iff` and `blackRoot_del_iff`)**: factoring out the small root-color lemmas `blackRoot_balance_B_TR_left`/`right` and `blackRoot_balLeft`/`balRight_of_blackRoot`/`of_red` avoided deep nested case-splits on `balance`'s 5-branch pattern match and cleanly gave both directions of `blackRoot o = true ↔ blackDeficitPath k t = true` without any fuel bound or `Sf` correctness invariants.
- **Unconditional BS without `Sf.del_inv`**: because `balRight` branch 3 builds `T B a x vx b` solely from the red left sibling `l`, `bh a = bh b + 1` and `noRedRed b` come directly from `isRBT l`, so BS needs neither `bh b'` nor any fuel bound (fuel exhaustion already gives `prop_DeleteValid = some false`).
- **Fuel refutation of unconditional FC**: constructing a valid RBT member deep enough to exhaust `fuel = 100000` requires a tree of height `> 50000` (at least `2^50000` nodes), so the witness `fcInput m` is defined symbolically via `completeBlack` over `(2 : Int) ^ m` and verified by induction without ever reducing `2 ^ 50000` in Lean's kernel.
