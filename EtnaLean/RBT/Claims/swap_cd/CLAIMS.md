# RBT/swap_cd claims
b: `k` is absent from `t`, and along `k`'s BST search path in `t` there is a black node `z` with a non-empty right subtree `d` and a red left child `y` where `k` takes two left turns (`k < y < z`), such that from `y`'s left child `a` down to `k`'s empty insertion leaf `E`, the BST search path of `k` strictly alternates black and red nodes (`B, R, ..., B, R, E`, including `a = E`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `RBT.Claims.swap_cd.bug_soundness` | Refutes `prop_InsertValid` (`isBST (Sb_swap_cd.insert x.k x.v x.t) = false`, via `sb_prop_InsertValid_fails`). Uses only `isBST x.t = true` from `Valid x`: `alternatesPath_sb_ins` shows the alternating suffix returns a red root into `y`'s left child (no invariant needed), so arm 1 builds `T B d z vz c` with `d` non-empty and all keys in `d` strictly greater than `z` (`isBST_swapped_false`); `hasBadBlack` is preserved by all 5 arms of `Sb_swap_cd.balance` and `blacken` since no arm destructures a black node. |
| FC | PROVED | `RBT.Claims.swap_cd.fix_correctness` | Directly from `SpecSf.prop_InsertValid_valid`, `SpecSf.prop_InsertPost_valid`, and `SpecSf.prop_InsertModel_valid` in `RBT.Lib.Sf`. Holds on every valid RBT (`member` is not used). |
| FS | PROVED | `RBT.Claims.swap_cd.fix_soundness` | Uses `consistentBlackHeight x.t = true` and `noRedRed x.t = true` from `Valid x` (does not need `isBST`). `sf_ins_color` proves `alternatesPath k B` and `alternatesPath k R` compute exact root-redness (for black-rooted subtrees) and root red-redness of `Sf.ins`. Off `member`, whenever arm 1 fires at `(y, z)` on `k < y < z`, `isSwapSiteAt = false` forces `d = E`, and `consistentBlackHeight` + `blackRoot c` force `bh c = 0` hence `c = E = d`, so swapping `c` and `d` is a no-op. |
| FS quantified (if FS is refuted) | not needed (FS PROVED) | `RBT.Claims.swap_cd.fix_changes_output` (extra) | Also proved: `Valid x → member x = true → Sb_swap_cd.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t` (from `sb_prop_InsertValid_fails` and `SpecSf.prop_InsertValid_valid`). Together with FS, `r = ¬member` is a clean exact footprint of the fix on valid RBTs (`¬r = b` exactly). |

effort: BS 252 lines (+ 12 shared `isRed`/`isRedRed` lines), FS 217 lines (+ 12 shared; + 11 lines for `fix_changes_output`); BS/FS uses Sf correctness? no — both BS and FS use only `RBT.Lib.Tree` (`isBST_T_iff`, `noRedRed_T_*`, `consistentBlackHeight_T_iff`, `bh`, `isRBT_iff`) and `SpecLib` (FC and the extra `fix_changes_output` use `SpecSf.prop_Insert*_valid` from `RBT.Lib.Sf`).

axioms:
```
'RBT.Claims.swap_cd.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.swap_cd.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.swap_cd.fix_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.swap_cd.fix_changes_output' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: Very little — the proof followed `OUTCOME.md` and `rocq-etna/rbt/swap_cd/Claims.v` cleanly. The only minor mechanical friction was discharging the default (5th) arm's four negated pattern-match hypotheses in `isRed_sb_balance_B` and `isRed_sf_balance_B`, and noticing that `sf_ins_color`'s `B` branch requires `blackRoot t = true` (since a red root always stays red after `ins` even when `k` is already in `t`, whereas `alternatesPath k B` returns `false` on red roots).
