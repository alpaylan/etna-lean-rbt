import Basalt.Combinators
import EtnaLean.RBT.Base
/-!
# ETNA RBT: Basalt generators for red-black trees

Basalt has no red-black tree example; these two generators are written for this workload's
`RBT.Tree` (`E` / `T c l k v r`, colours `R` / `B`, `Int` keys and values). Neither calls
`Impl.lean`, so the input distribution does not depend on the active mutant.

- `Tree.genByInsertion`: the Basalt version of the `bespoke` strategy (`Strategies.lean`'s
  `genTree 20`): a size `sz ∈ [1, 20]`, `sz` key-value pairs (keys in `[-20, 20]` as `genZ`,
  values in `[-10, 10]` as Plausible's `Arbitrary Int` at the default size 10, key before value as
  `genKvs`), folded right to left into `E` with `genInsert`, a copy of `Strategies.lean`'s private
  generator-only correct insert (`Impl.lean`'s base `blacken`, `balance`, `ins`, `insert`).
- `Tree.genDirect`: red-black trees built directly, in the spirit of Michael Hicks' direct BST
  generator (https://github.com/mwhicks1/etna-lean-bst-basalt, `Bst/Gen.lean`, `Tree.genDirect`,
  and Basalt's `BasaltExamples/BST/Weighted.lean`): a black height first, then a tree whose keys
  are drawn from a shrinking interval (`Tree.genRB`).
-/

namespace BasaltRbt
open RBT Color Tree

def keyLo : Int := -20
def keyHi : Int := 20
/-- Values range over `[-valueBound, valueBound]`: Plausible's `Arbitrary Int` at size 10. -/
def valueBound : Int := 10

/-! ## By insertion -/

/-! The generator-only correct insert: a copy of `Strategies.lean`'s `genBlacken`, `genBalance`,
`genIns` and `genInsert` (the base code of `Impl.lean`'s `blacken`, `balance`, `ins` and `insert`),
not subject to mutation. -/

private def genBlacken : Tree → Tree
  | E => E
  | T _ a x vx b => T B a x vx b

private def genBalance (col : Color) (tl : Tree) (key val : Int) (tr : Tree) : Tree :=
  match col, tl, key, val, tr with
  | B, T R (T R a x vx b) y vy c, z, vz, d => T R (T B a x vx b) y vy (T B c z vz d)
  | B, T R a x vx (T R b y vy c), z, vz, d => T R (T B a x vx b) y vy (T B c z vz d)
  | B, a, x, vx, T R (T R b y vy c) z vz d => T R (T B a x vx b) y vy (T B c z vz d)
  | B, a, x, vx, T R b y vy (T R c z vz d) => T R (T B a x vx b) y vy (T B c z vz d)
  | rb, a, x, vx, b => T rb a x vx b

private def genIns (x vx : Int) : Tree → Tree
  | E => T R E x vx E
  | T rb a y vy b =>
    if x < y then genBalance rb (genIns x vx a) y vy b
    else if y < x then genBalance rb a y vy (genIns x vx b)
    else T rb a y vx b

def genInsert (key val : Int) (t : Tree) : Tree := genBlacken (genIns key val t)

/-- `Strategies.lean`'s `genTree maxSz` in Basalt: `sz ∈ [1, maxSz]` pairs (key in `[keyLo, keyHi]`,
value in `[-valueBound, valueBound]`), inserted with `genInsert` by `foldr`. -/
def Tree.genByInsertion [Gen G] (maxSz : Nat) (h : 1 ≤ maxSz := by gen_side_condition) : G Tree := do
  let sz ← chooseNat 1 maxSz h
  let kvs ← vectorOf sz (do
    let k ← chooseInt keyLo keyHi (by decide)
    let v ← chooseInt (-valueBound) valueBound (by decide)
    pure (k, v))
  pure (kvs.foldr (fun (k, v) t => genInsert k v t) E)

/-! ## Direct -/

/-- The fewest keys of a red-black tree of black height `n` (black nodes on every root-to-`E`
path, `E` not counted): `2 ^ n - 1`, the complete all-black tree. -/
def minKeys (n : Nat) : Int := 2 ^ n - 1

/-- `Tree.genRB bh redOk lo hi`: a tree with
- keys strictly increasing in order, all in `[lo, hi]` (a BST: each node's key is drawn from the
  interval its ancestors leave, and its subtrees get `[lo, k - 1]` and `[k + 1, hi]`);
- black height exactly `bh`: every path from the root to an `E` has `bh` black nodes;
- no red node with a red child (a red node's children are generated with `redOk = false`);
- a black root (or `E`) when `redOk = false`;
- values in `[-valueBound, valueBound]`,

provided the interval holds at least `minKeys bh` keys (`lo + minKeys bh ≤ hi + 1`). A node's key
is drawn so that both subintervals keep enough keys for the subtrees' black height, so the
precondition holds at every recursive call and the `return E` fallbacks are never reached.

At black height `n + 1` the root is black (subtrees of black height `n`, any root colour) or, when
`redOk` and the interval is large enough, red with weight 1 each (subtrees of black height `n + 1`
with black roots). At black height `0` the tree is `E`, or, when `redOk` and `lo ≤ hi`, with
weight 1 each, a red leaf `T R E k v E`. -/
def Tree.genRB [Gen G] (bh : Nat) (redOk : Bool) (lo hi : Int) : G Tree := do
  match bh with
  | 0 =>
    if h : redOk = true ∧ lo ≤ hi then
      frequency! [
        (1, fun () => pure E),
        (1, fun () => do
          let k ← chooseInt lo hi (by omega)
          let v ← chooseInt (-valueBound) valueBound (by decide)
          return T R E k v E)
      ] (by simp)
    else
      return E
  | n + 1 =>
    let c ← if redOk && decide (lo + minKeys (n + 1) ≤ hi - minKeys (n + 1)) then
        elements [B, R] (by simp)
      else
        pure B
    match c with
    | R =>
      if h : lo + minKeys (n + 1) ≤ hi - minKeys (n + 1) then
        let k ← chooseInt (lo + minKeys (n + 1)) (hi - minKeys (n + 1)) (by omega)
        let v ← chooseInt (-valueBound) valueBound (by decide)
        let l ← Tree.genRB (n + 1) false lo (k - 1)
        let r ← Tree.genRB (n + 1) false (k + 1) hi
        return T R l k v r
      else
        return E
    | B =>
      if h : lo + minKeys n ≤ hi - minKeys n then
        let k ← chooseInt (lo + minKeys n) (hi - minKeys n) (by omega)
        let v ← chooseInt (-valueBound) valueBound (by decide)
        let l ← Tree.genRB n true lo (k - 1)
        let r ← Tree.genRB n true (k + 1) hi
        return T B l k v r
      else
        return E
partial_fixpoint

/-- The largest black height a tree over `[keyLo, keyHi]` can have: `minKeys 5 = 31 ≤ 41`
keys, `minKeys 6 = 63 > 41`. -/
def maxBlackHeight : Nat := 5

/-- A valid red-black tree over `[keyLo, keyHi]`: a black height uniform in
`[0, maxBlackHeight]`, then `Tree.genRB bh false keyLo keyHi`. Every result is a BST with keys in
`[keyLo, keyHi]`, black-balanced, with no red node having a red child, and a black root (or `E`). -/
def Tree.genDirect [Gen G] : G Tree := do
  let bh ← chooseNat 0 maxBlackHeight (by decide)
  Tree.genRB bh false keyLo keyHi

end BasaltRbt
