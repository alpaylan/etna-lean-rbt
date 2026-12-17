# etna-lean-rbt

RBT (red-black tree) property-based testing workload for
[Etna](https://github.com/alpaylan/etna-cli), in Lean 4.

ETNA's RBT workload ported to native Lean 4 (no extraction), so the bug-quantification claims
on the `bug-quantification-proofs` branch are proved over the workload code itself and trust
nothing beyond Lean's kernel.

- Lean `v4.36.0`, Plausible `v4.36.0` (through the shared library).
- Source: github.com/jwshii/etna, `workloads/Coq/RBT` (line-by-line port of `etna-rocq-rbt`
  `80901a5e`), and `workloads/Haskell/RBT` (the Kahrs-style deletion, after
  `Untyped.hs`). `no_balance_insert_2` uses `ins x vx b`, as in `etna-rocq-rbt`, rather than
  `jwshii/etna`'s `insert x vx b`.
- Shared support library: [etna-lean-lib](https://github.com/alpaylan/etna-lean-lib)
  (`EtnaLean.Prop`, `EtnaLean.Test`, `EtnaLean.Runner`).
- Part of [ephyra](https://github.com/datadog-labs/ephyra).

## Usage

```
etna experiment create my-exp
etna workload add https://github.com/alpaylan/etna-lean-rbt
```

Directly, on the code currently active in `Impl.lean`:

```
lake build
lake exe etna list
lake exe etna RBT active <property|all> <strategy> [--seed N] [--size N] [--attempts N] [--shrink] [--shrink-steps N]
lake exe etna RBT active all bespoke --seed 0 --attempts 2000
```

To test a mutant, activate it with [marauders](https://github.com/alpaylan/marauders), rebuild,
and run; `marauders reset` restores the correct code:

```
marauders set --variant insert_1 --path EtnaLean/RBT/Impl.lean
lake build
lake exe etna RBT active InsertPost bespoke --seed 0 --attempts 100000
marauders reset --path EtnaLean/RBT/Impl.lean
```

The workload has a single variant, `active`: whatever code is active in `Impl.lean` (the
correct code when no mutation is set). The name is this repo's choice; etna-cli does not
interpret it (`steps.json` passes it literally). One JSON line per (property, strategy) run,
on stdout: `{"variant", "property", "strategy", "seed", "size", "attempts", "tests",
"discards", "gen_errors", "status", "foundbug", "time_s", "counterexample"}`, plus `"shrunk"`
with `--shrink`. `status` is etna-cli's: `FoundBug`, `GaveUp` (every attempt discarded) or
`Passed`. `counterexample` is the list of the inputs' `repr`s, in the test's argument order, or
`null`. With `--shrink`, a found run also prints `shrunk`: the counterexample after greedy
shrinking (at most `--shrink-steps` steps, default 10000), itself a failing input; shrinking
does not change the run's generation, `tests` or `counterexample`. The shrinkers are derived
`Shrinkable` instances for `Color` and `Tree` (`Strategies.lean`) and Plausible's for `Int`. The
default is `--attempts 200000`, `--size 10`, `--seed 0`. A run is deterministic per seed.

## Layout

```
EtnaLean/RBT/Base.lean        Color, Tree, fuel (shared by the correct code and every mutant)
EtnaLean/RBT/Impl.lean        the implementation; the mutants are marauders variations
EtnaLean/RBT/Props.lean       the properties, as a record
EtnaLean/RBT/SpecLib.lean     the specification's reference functions (isRBT, toList, models)
EtnaLean/RBT/Spec.lean        the 10 properties, over the active code (RBT.Impl)
EtnaLean/RBT/Strategies.lean  the generator strategies and the property tests
EtnaLean/RBT/Registry.lean    the runner's workload (RBT.workload, variant `active`)
Main.lean                     the runner (Etna.runMain [RBT.workload])
results/rbt-seed0.jsonl       the campaign (seed 0, 10^5 attempts per run)
```

### Mutations and marauders

`Impl.lean` marks the mutants in marauders' Lean comment syntax
([marauders](https://github.com/alpaylan/marauders), marker `|`), so `marauders list` and
etna-cli see all 15:

```
  /-| -/
  <base (correct) code>
  /-|| swap_cd -/
  /-|
  <the variant's code>
  -/
  /- |-/
```

`marauders set --variant <m>` comments the base code out and uncomments variant `m` in every
variation that has one; `marauders reset` restores the file byte for byte. Mutants are selected
this way only: there is no generated per-mutant code. Before building, etna-cli resets every variation
and activates the test's mutation in `Impl.lean` (`marauders::reset_all` + `set_variant`); the
build step is `lake build`, and the `solve` capability runs
`lake exe etna RBT active ${property} ${strategy} --seed ${seed}` on the code it built.

## Strategies

- `bespoke`: `BespokeGenerator.v`'s `gen_tree 20`: picks `sz ∈ [1, 20]`, generates `sz`
  pairs with keys in `[-20, 20]` and arbitrary `Int` values, and inserts them into `E` with the
  correct insert (a private, unmarked copy of `Impl.lean`'s base `insert` in
  `Strategies.lean`). Key arguments are drawn from `[-20, 20]`, values from `Arbitrary Int`.
  **Deviation from ETNA:** Coq ETNA's `gen_tree` builds the trees with `Impl.v`'s, possibly
  mutated, `insert`; this port builds them with the correct insert, so the input distribution
  does not depend on the active mutant (as in the port's campaign).
- `typeBased`: `TypeBasedGenerator.v`: derived `Arbitrary` for `Color` and `Tree`, and
  `Arbitrary Int` for keys and values.

## Properties

`InsertValid`, `DeleteValid`, `InsertPost`, `DeletePost`, `InsertModel`, `DeleteModel`,
`InsertInsert`, `InsertDelete`, `DeleteInsert`, `DeleteDelete` (`Spec.v`, line by line).
Whenever `delete` returns `none` (fuel exhausted), the property evaluates to `false` (not a
discard), as in `etna-rocq-rbt`.

## Mutations

`delete_4`, `insert_1`, `insert_2`, `insert_3`, `delete_5`, `miscolor_insert`,
`miscolor_delete`, `miscolor_balLeft`, `miscolor_balRight`, `miscolor_join_1`,
`miscolor_join_2`, `no_balance_insert_1`, `no_balance_insert_2`, `swap_bc`, `swap_cd`.

`etna.toml` lists, per mutation, every property the campaign found, with one witness each: a
shrunk counterexample from the seed-0 campaign. For a found run in `results/rbt-seed0.jsonl`
(the one with the shortest `counterexample` when both strategies found it), the witness is the
`shrunk` value of that row rerun with `--shrink` (same property, strategy, seed, size and
attempts), written as `(arg1 arg2 ...)`: the inputs' Lean `repr`s in argument order, whitespace
collapsed, each non-atomic argument in parentheses (the same form as the Rocq workloads).

`etna.toml` starts with a baseline group (`mutations = []`, all 10 properties, no witnesses), so
etna-cli runs the correct code too. Each mutation group has a `[tasks.injection]` block (`kind =
"marauders"`, the line of the variant's header in `EtnaLean/RBT/Impl.lean` and the function it is
in) and a `[tasks.bug]` block (the invariant the mutant breaks, and how, written from the code).

In `results/rbt-seed0.jsonl`, `variant` names the mutant under test (`Sf`: the correct code).
The campaign ran in the port, where each mutant was its own module; here a row is reproduced by
`marauders set --variant <variant>` (nothing for `Sf`), `lake build`, and
`lake exe etna RBT active <property> <strategy> --seed <seed> --size <size> --attempts <attempts>`,
which gives the same `foundbug`, `counterexample` and `tests`, with `status` `FoundBug` for
the found rows (the printed `variant` is `active`; the campaign's rows predate the `status`
field).

## Campaign results

From the port's status (2026-12-15):

Ported from `etna-rocq-rbt` (`80901a5e`): 15 mutants, 10 properties, `bespoke` (`gen_tree 20`)
and `typeBased` strategies. `Sf` passes all 10 properties under both strategies.
- **Campaign** (`results/rbt-seed0.jsonl`, 320 runs, 10^5 attempts): **58/58** non-union ETNA
  tasks found (plus 2 extra finds: `delete_5`/`miscolor_insert` × `InsertDelete`). `bespoke`
  caught all 60/60; `typeBased` caught 27/60.

## Basalt strategies

Two more strategies, `basaltDirect` and `basaltByInsertion`, run the same 10 properties (the active
`Impl.lean`'s `Spec.props`, called, not copied) under [Basalt](https://github.com/hgoldstein95/basalt)
(commit `ffca97ec79534b2f75b50058cfb8655a24416920`, MIT), a library of random generators for PBT.

**Packaging.** Basalt requires Mathlib (`v4.36.0`) and SplitMix, so it lives in its own Lake package,
`basalt/`: it requires this workload (`require «etna-lean-rbt» from ".."`, which brings
etna-lean-lib) and Basalt. The root package does not depend on it and stays Mathlib-free.

**Generators** (`basalt/BasaltRbt/Gen.lean`; Basalt has no red-black tree example, so both are
written for this workload). Neither calls `Impl.lean`, so the input distribution does not depend on
the active mutant.

- `basaltByInsertion`: the Basalt version of `bespoke`: a size `sz ∈ [1, 20]`, `sz` key-value pairs
  (keys in `[-20, 20]`, values in `[-10, 10]`), inserted into `E` with a private, generator-only copy
  of the correct insert.
- `basaltDirect`: red-black trees built directly, in the spirit of Michael Hicks' direct BST
  generator ([mwhicks1/etna-lean-bst-basalt](https://github.com/mwhicks1/etna-lean-bst-basalt)) and
  Basalt's `BasaltExamples/BST/Weighted.lean`: a black height in `[0, 5]`, then `Tree.genRB`, which
  draws each node's key from the interval its ancestors leave. Every result is a BST with keys in
  `[-20, 20]`, black-balanced, with no red node having a red child and a black root (checked on 10^5
  samples: all satisfy the workload's own validity predicate).

Each property draws its arguments in its argument order, the trees from the generator, keys from
`[-20, 20]` and values from `[-10, 10]` (as `bespoke` does), then `assume`s on `none` and `check`s on
`some b` (`basalt/BasaltRbt/Props.lean`).

**Running.** When running standalone, fetch Mathlib's build cache in `basalt/` once before the first Basalt
build (under etna-cli the setup step does it, below); without it Lake builds Mathlib from source:

```
cd basalt
lake exe cache get
lake build
lake exe etna_basalt RBT active <property|all> <basaltDirect|basaltByInsertion> [--seed N] [--attempts N]
```

The JSON line is the root runner's; a run is deterministic in its seed and attempt budget (Basalt's
generator is reseeded with `SplitMix.ofSeed seed` before each property). There is no `--shrink`.
`steps.json` keys its setup, build and solve steps on the strategy (a `Match` over the tags
`plausible` and `basalt`). For a Basalt strategy, setup fetches Mathlib's cache in `basalt/` once per
workload checkout (`"once": true`) and the build runs `lake build` at the root and then in `basalt/`;
for a Plausible strategy both are no-ops beyond the root `lake build`, so a Plausible experiment never
downloads or builds Mathlib. etna-cli builds before each task whose strategy needs a different build
than the last one, so Basalt is built outside the timed solve. Solve runs `lake exe etna ...` at the
root or `lake exe etna_basalt ...` in `basalt/`. This needs an etna-cli with strategy-keyed builds
(alpaylan/etna-cli#87, after 0.2.0; 0.2.0 rejects a `Match` on the strategy in build steps).

**Results.** `results/rbt-basalt-seed0.jsonl`: every (variant, property, Basalt strategy), seed 0,
10^5 attempts per run (`variant` is the activated mutant, `Sf` for the base code).

- Base code: all 20 runs `Passed`, no discards.
- Under each of the two strategies, the failures found are exactly the 60 (mutation, property) pairs
  of `etna.toml`'s task list: none missing, none extra. Median tests to the failure: 28
  (`basaltDirect`) and 39.5 (`basaltByInsertion`); the most is 12049 (`miscolor_balLeft` /
  DeleteDelete under `basaltDirect`).

## Findings about ETNA's RBT workload

- **Two finds outside ETNA's task list.** `delete_5` × `InsertDelete` and `miscolor_insert` ×
  `InsertDelete` fail, but are not tasks in ETNA's task list (`tool/benchtool/Tasks.py`).
- **Fuel.** `Impl.v`'s `fuel` is `Axiom fuel : nat. Extract Constant fuel => "100000".`; here it
  is a definition with the extracted value. The correct code's deletion needs a bound on the
  input: fix correctness (FC) for the 7 delete mutants is RESTRICTED (`2 * Sf.size t < fuel`),
  symbolically refuted without the bound, and fix sufficiency for `delete_5` is RESTRICTED
  (`2 * height t < fuel`). Bug sufficiency needs no bound: fuel exhaustion returns `none`,
  which falsifies the `Delete*` properties.
- **`no_balance_insert_2`** differs between `jwshii/etna` (`insert x vx b`) and `etna-rocq-rbt`
  (`ins x vx b`); this port follows `etna-rocq-rbt`.

The proofs (blind predicates and claims per mutant, and the correct-code library) are on the
[`bug-quantification-proofs`](https://github.com/alpaylan/etna-lean-rbt/tree/bug-quantification-proofs)
branch; see its `PROOFS.md`.

## Open questions

- **Mutation sets.** A test with more than one mutation activates all of them in `Impl.lean`
  (one `set_variant` each) and the runner tests the combined code; the campaign and
  `etna.toml`'s tasks only cover single mutations, and of two mutants of the same variation
  (e.g. `insert_1` and `insert_2`) only the last one set is active.
- **Budget.** `solve` passes `--seed ${seed}` and keeps the runner's default 200000 attempts
  (the campaign used 10^5); the runner does not catch `SIGTERM`, so a timed-out trial has no
  counts.
- **Witnesses are not consumed yet:** no `test`/`shrink` capability reads them.
- Only the `solve` capability is provided.
