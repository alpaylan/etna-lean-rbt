# RBT/swap_bc claims
b: The key `x.k` is not in `x.t`, and its BST search path in `x.t` passes through a black node `T B _ x _ (T R l z _ _)` with `x < x.k < z` (a black-to-red right-then-left turn) into a non-empty subtree `l` whose remaining search path to `E` strictly alternates black and red nodes `(B, R)+`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `RBT.Claims.swap_bc.bug_soundness` | On a valid member, `Sb_swap_bc.ins` hits the buggy 3rd arm with a non-empty black subtree `l0` whose recursive insertion returns `T R B1 y1 w1 (T B c1 z1 u1 d1)` with `y < y1 < z1`. Swapping `B1` and `C1` puts both `y < y1` and `z1 > y1` in the left child of `y1` (`Mixed y1`), establishing `Inv`, which is preserved by every enclosing `Sb_swap_bc.balance` (`bal_inv_l`/`bal_inv_r` using `RRsep`) and `blacken`. Thus `isBST (Sb_swap_bc.insert x.k x.v x.t) = false` (`isBST_sb_insert_false`), so `prop_InsertValid` returns `some false` and `¬ P x`. |
| FC | PROVED | `RBT.Claims.swap_bc.fix_correctness` | Direct from `RBT.SpecSf.prop_InsertValid_valid`, `prop_InsertPost_valid`, and `prop_InsertModel_valid` (holds on every valid input). |
| FS | PROVED | `RBT.Claims.swap_bc.fix_soundness` | On any tree satisfying `noRedRed`, `alternatingPath k true s = (blackRoot s && redb (Sf.ins k v s))` and `alternatingPath k false s = rrb (Sf.ins k v s)` (`alternatingPath_sf`). Off `hasBadRLOnPath`, every call to `balance` either does not match the mutated 3rd arm or has `l0 = E`, where `ins k v E = T R E k v E` has `b' = c' = E` so the swap is a no-op (`ins_eq_of_not_hasBadRLOnPath`). |
| FS quantified (if FS is refuted) | not needed (FS PROVED) | `RBT.Claims.swap_bc.footprint_exact` (extra) | Also proved: `Valid x → member x = true → Sb_swap_bc.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t` (buggy output fails `isBST`, correct output satisfies `isBST`). Together with `fix_soundness`, `r = ¬member` is an exact, pure-input footprint (`¬r = b` exactly). |

effort: BS 394 lines (+ 53 `Sb` color/`alternatingPath` + 41 shared helpers = 488 lines), FS 93 lines (+ 55 `Sf` color/`alternatingPath` + 41 shared helpers + 10 `footprint_exact` = 199 lines; total `Claims.lean` 697 lines); BS/FS uses Sf correctness? no — both BS and FS use only `RBT.Lib.Tree` (`isRBT_iff`, `noRedRed_T_iff`, `noRedRed_T_R`, `noRedRed_T_B`) and do not depend on `RBT.Lib.Sf`. (Only `fix_correctness` uses `SpecSf.prop_Insert*_valid` and the extra `footprint_exact` uses `Sf.isRBT_insert`.)

axioms:
```
'RBT.Claims.swap_bc.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.swap_bc.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.swap_bc.fix_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.swap_bc.footprint_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
1. Finding a BST-violation invariant preserved across enclosing `Sb_swap_bc.balance` calls (including further firings of the buggy swap arm): the symmetric `Mixed y s` predicate (keys in `s` are neither all `< y` nor all `> y`) together with `Inv` and `RRsep` (red-with-red-child nodes keep left/right keys separated around their root) carries the violation cleanly through all 5 arms of `balance` on both sides.
2. Proving `y1 < z1` in the red-rooted output `T R B1 y1 w1 (T B c1 z1 u1 d1)` of `Sb_swap_bc.ins` on a non-empty black subtree without appealing to `Sf`'s `isBST_ins` (even if an inner buggy swap already corrupted that subtree): `every_ins_sb` suffices in all four rotation arms of `ins_sb_B_red_shape`, keeping BS completely independent of `RBT.Lib.Sf`.
3. Taming Lean 4's `split` on the 5-arm nested pattern match of `balance`: extracting `rrb_eq_false_of_not_rr` and the four explicit arm equations `balance_sb_arm1`–`balance_sb_arm4` avoided brittle binder lists and made `ins_sb_B_red_shape` and `balance_eq_of_no_swap` fast and readable.
