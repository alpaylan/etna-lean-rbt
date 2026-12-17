# RBT/miscolor_insert claims
b: The input tree `x.t` is non-empty (`x.t ≠ E`) and the inserted key `x.k` does not already occur anywhere in `x.t`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `RBT.Claims.miscolor_insert.bug_soundness` | On any `noRedRed` tree, `Sb_miscolor_insert.ins` inserts a black leaf `T B E k v E`, preserves `noRedRed` and `blackRoot`, and never triggers `balance` (`sb_balance_eq_T_of_noRedRed`, `sb_ins_preserves_noRedRed_and_blackRoot`). When `t` is non-empty and `k` is absent, replacing an empty leaf `E` (`bh = 0`) with `T B E k v E` (`bh = 1`) breaks `consistentBlackHeight` at its parent and propagates to the root (`sb_ins_breaks_cbh`), unaffected by `blacken` (`consistentBlackHeight_blacken_eq`). Does not even use `isBST`. |
| FC | PROVED | `RBT.Claims.miscolor_insert.fix_correctness` | Directly from `RBT.SpecSf.prop_InsertValid_valid` (holds for all valid inputs; `member x = true` is unused). |
| FS | PROVED | `RBT.Claims.miscolor_insert.fix_soundness` | If `t = E`, both `Sb` and `Sf` return `T B E k v E` after `blacken`. If `t ≠ E` and `member x = false`, then `keyAbsent k t = false` gives `∃ kv ∈ toList t, kv.1 = k` (`exists_mem_of_keyAbsent_false`); on a BST (`isBST t = true`), `ins` follows the BST order straight to the existing node with key `k` without ever hitting the mutated `E` branch, so `Sb.ins = Sf.ins` (`sb_ins_eq_sf_ins_of_mem`) and `Sb.insert = Sf.insert`. Note: `Valid` (`isBST`) is needed for FS because `keyAbsent` checks all nodes via `every`, so on a non-BST like `T B (T B E 2 0 E) 1 0 E` with `k = 2`, `member` is `false` yet `ins` descends right to `E` and `Sb ≠ Sf`. |
| FS quantified (if FS is refuted) | n/a (FS PROVED) | `RBT.Claims.miscolor_insert.fix_changes_output` (extra) | FS holds as stated; no projection or refinement is needed. Extra: on every valid input with `member x = true`, `Sb x ≠ Sf x` (via `bug_soundness` and `fix_correctness`), so `r = ¬member` is a pure-input exact footprint on valid inputs (no collateral change outside `b`). |

effort: BS 103 lines, FS 72 lines (63 lines + 9 lines of `blacken`/`balance` bridging; +9 lines for extra `fix_changes_output`); BS/FS uses Sf correctness? no — BS and FS use only basic `RBT.SpecLib` lemmas from `EtnaLean/RBT/Lib/Tree.lean` (`isRBT_iff`, `noRedRed_T_iff`, `consistentBlackHeight_T_iff`, `isBST_T_iff`, `bh`). Only FC (`fix_correctness`) and the extra exact-footprint lemma (`fix_changes_output`) use `RBT.SpecSf.prop_InsertValid_valid` from `EtnaLean/RBT/Lib/Sf.lean`.

axioms:
```
'RBT.Claims.miscolor_insert.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_insert.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_insert.fix_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.miscolor_insert.fix_changes_output' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: Very little, matching `OUTCOME.md`. One small simplification over the Rocq guide was observing that `Sb_miscolor_insert.ins` preserves `noRedRed` and `blackRoot` unconditionally (without needing `keyAbsent`), which makes the `balance`-is-identity step reusable across all branches. The only minor difference from the Rocq guide is that this Lean blind predicate defines `keyAbsent` via `SpecLib.every` rather than BST search `contains`, so FS uses `isBST` from `Valid` to route the descent toward the existing occurrence of `k`.
