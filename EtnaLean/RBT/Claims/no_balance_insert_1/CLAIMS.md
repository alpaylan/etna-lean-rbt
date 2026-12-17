# RBT/no_balance_insert_1 claims
b: `k` is a new key (not already in `t`) whose BST search path in `t` ends at an empty leaf `E` with a suffix of the form `(B, left) (R, left|right) ((B, right) (R, left|right))* E` — i.e., descending left from a black node into a red child, followed by zero or more alternating right-descents from black nodes into red children (with any left or right step from each red node) down to `E`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `RBT.Claims.no_balance_insert_1.bug_soundness` | Along `endsInBlackRightRedChain`, `Sb.ins` always returns a red root (`endsInBlackRightRedChain_isRed`, unconditional). At a triggering black node (`triggersAtNode`), omitting `balance` on the left produces a `Bad` violation (a black node with a root red-red left child), which is preserved upward through left steps, right-branch `balance`, and `blacken` (`pathTriggers_Bad`, `Bad_balance_right`, `Bad_blacken`), forcing `noRedRed (Sb.insert k v t) = false` (`Bad_not_noRedRed`). `Valid` is used only so `prop_InsertValid` does not discard. |
| FC | PROVED | `RBT.Claims.no_balance_insert_1.fix_correctness` | Direct from `SpecSf.prop_InsertValid_valid` (holds on every valid input; `member` unused). |
| FS | PROVED | `RBT.Claims.no_balance_insert_1.fix_soundness` | Uses `noRedRed x.t = true` (from `Valid`). On any black-rooted `noRedRed` tree, `isRed (Sb.ins k v t) = true → endsInBlackRightRedChain k t = true` (`endsInBlackRightRedChain_of_isRed_sb_ins`). Hence when `pathTriggers k t = false`, no left-branch call to `Sb.ins` at a black node ever produces a root red-red violation, so `Sf.balance B` falls through to `T B` and `Sb.ins k v t = Sf.ins k v t` (`sb_ins_eq_sf_ins`). `Valid` (`noRedRed`) is needed: on the non-RBT `T B (T R (T R E 0 0 E) 1 0 E) 2 0 E` with `k = 1`, `member` is `false` while `Sb` leaves the pre-existing red-red violation and `Sf` rebalances it. |
| FS quantified (if FS is refuted) | n/a (FS PROVED) | `RBT.Claims.no_balance_insert_1.fix_changes_output` (extra) | FS holds as exact output equality, so no projection or refinement is needed. Extra: `Valid x → member x = true → Sb x ≠ Sf x` (from BS + FC), so `r = ¬member` is an exact footprint on valid inputs (pure input predicate, not a control-flow shadow; `¬r = b` exactly). |

effort: BS 167 lines (+ 55 shared helper lines), FS 152 lines (+ 13 lines for exact-footprint `fix_changes_output`, + 55 shared helper lines; 419 lines total); BS/FS uses Sf correctness? no — neither `bug_soundness` nor `fix_soundness` uses `RBT.Lib.Sf` correctness theorems (only `RBT.Lib.Tree`'s `isRBT_iff`, `noRedRed_T_iff`, `noRedRed_T_B`, `noRedRed_T_R`, `blackRoot`). Only `fix_correctness` (and the extra `fix_changes_output` via BS+FC) uses `SpecSf.prop_InsertValid_valid`.

axioms:
```
'RBT.Claims.no_balance_insert_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.no_balance_insert_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.no_balance_insert_1.fix_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.no_balance_insert_1.fix_changes_output' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: Very little — in fact, cleaner than both OUTCOME.md and the Rocq proof predicted. Because `member` only follows right-side chains in `endsInBlackRightRedChain` (matching the exact cases where `Sb.ins` actually produces a red root), `Bad` gives an unconditional proof of BS with no inductive invariant on ancestors (no `noRedRed` needed until `Valid` prevents discard in `prop_InsertValid`). For FS, the converse `isRed (Sb.ins k v t) = true → endsInBlackRightRedChain k t = true` holds directly by structural induction on black-rooted `noRedRed` trees, avoiding the fuel/size-indexed mutual induction needed for Rocq's `grows_red`. The only Lean-specific boilerplate was bridging the separate namespace copies `Sb_no_balance_insert_1.blacken`/`balance` to `Sf.blacken`/`balance`.
