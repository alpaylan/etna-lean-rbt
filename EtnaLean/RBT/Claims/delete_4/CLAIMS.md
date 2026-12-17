# RBT/delete_4 claims
b: The input tree `x.t` is non-empty (`T _ _ y _ _`) and the deletion key `x.k` is not equal to the root key `y`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `RBT.Claims.delete_4.bug_soundness` | `Valid x → member x = true → ¬ P x` (unconditional, no fuel bound). Refutes `prop_DeletePost` at the root key `k2 = y` (`sb_prop_DeletePost_fails`): when `x.t = T c a y vy b` with `x.k ≠ y`, `Sb_delete_4.del` recurses directly into `a` (if `x.k < y`) or `b` (if `y < x.k`), discarding `(y, vy)` and the sibling subtree. Every `Sb_delete_4` helper (`blacken`, `redden`, `balance`, `balLeft`, `_join`, `del`) preserves `every p` for arbitrary `p : Int → Bool`, so either `delete` returns `none` (immediately falsifying `prop_DeletePost`) or its output satisfies `every (z < y)` / `every (y < z)`, forcing `find y t' = none ≠ some vy`. Only `isBST` from `Valid` is needed. |
| FC | RESTRICTED (`2 * Sf.size x.t < fuel`); REFUTED without it | `RBT.Claims.delete_4.fix_correctness`; `RBT.Claims.delete_4.fix_correctness_refuted_without_fuel` | Under `2 * Sf.size x.t < fuel` (the `RBT.Lib.Sf` fuel bound), `Pf x` follows directly from `SpecSf.prop_DeletePost_valid` and `SpecSf.prop_DeleteModel_valid` (`member` is unused). Without a fuel bound, FC is REFUTED by the symbolic witness `fcWitness = ⟨fullBlack 0 50000, -1⟩`: a valid complete all-black RBT of height `50000` (`isRBT_fullBlack`) with root key `2^49999 - 1 ≠ -1` (`member_fullBlack_succ`), where `Sf.del` walks down the left spine consuming 2 fuel per level (`del` → `delLeft` → `del`) and exhausts `fuel = 100000` (`sf_del_fullBlack_none`), returning `none` and falsifying `prop_DeleteModel`. |
| FS | PROVED | `RBT.Claims.delete_4.fix_soundness` | `Valid x → member x = false → Sb_delete_4.delete x.k x.t = Sf.delete x.k x.t` (unconditional: neither `Valid` nor a fuel bound is needed). Off b, either `x.t = E` (both return `some E`) or `x.t = T c a y vy b` with `x.k = y`, where both `del` definitions take the `else` branch `join a b` followed by `blacken`; pure syntactic equality of the unchanged helpers (`sb_blacken_eq_sf_blacken` through `sb_join_eq_sf_join`) closes the equality (even if `join` exhausts fuel and both return `none`). |
| FS quantified (if FS is refuted) | not needed (FS PROVED) | `RBT.Claims.delete_4.fix_changes_output` (extra) | Also proved under `2 * Sf.size x.t < fuel`: `Valid x → member x = true → Sb_delete_4.delete x.k x.t ≠ Sf.delete x.k x.t` (from `sb_prop_DeletePost_fails` vs `SpecSf.prop_DeletePost_valid`, via `sb_find_eq_sf_find`). Together with FS, `r = ¬b` is an exact, pure-input footprint within the fuel bound. (Without a fuel bound, both `Sb` and `Sf` return `none` on `⟨fullBlack 0 100000, -1⟩`.) |

effort: BS 209 lines, FS 70 lines (+ 25 lines for extra `fix_changes_output`; FC is 6 lines restricted + 125 lines for the symbolic refutation without fuel); BS/FS uses Sf correctness? no — BS uses only `RBT.SpecLib` and `RBT.Lib.Tree` (`isRBT_iff`), and FS uses only syntactic helper equalities between `Sb_delete_4` and `Sf` (FC and the extra `fix_changes_output` use `SpecSf.prop_DeletePost_valid` and `SpecSf.prop_DeleteModel_valid` from `RBT.Lib.Sf`).

axioms:
```
'RBT.Claims.delete_4.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.delete_4.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.delete_4.fix_correctness_refuted_without_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.delete_4.fix_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.delete_4.fix_changes_output' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: Very little, as `OUTCOME.md` predicted. Two minor mechanical details: (1) keeping the symbolic FC refutation (`fullBlack 0 50000`) polymorphic in `n` (`fix_correctness_refuted_at`) and instantiating `n = 49999` only at the top-level theorem avoids any kernel reduction of the height-50000 tree; (2) `Sb_delete_4` and `Sf` live in separate namespaces so Lean compiles distinct pattern matchers for identical functions (`balance`, `balLeft`, `_join`, `prop_DeletePost`), requiring explicit `split`/`cases` steps to bridge them.
