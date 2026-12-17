import Plausible
import EtnaLean.Test
import EtnaLean.RBT.Props
/-!
# ETNA RBT: generator strategies and the property tests

Ports of `workloads/Coq/RBT/Strategies/`:
- `bespoke`: `BespokeGenerator.v`'s `gen_tree 20`: picks `sz ∈ [1, 20]`, generates `sz` pairs
  with keys in `[-20, 20]` and arbitrary `Int` values, and inserts them into `E` with the
  correct insert (`genInsert` below, not `RBT.Impl.insert`), so the input distribution does not
  depend on the active mutant. (Coq ETNA's `gen_tree` uses `Impl.v`'s, possibly mutated,
  `insert`.) Key arguments are drawn from `[-20, 20]` (`genZ`), values from `Arbitrary Int`.
- `typeBased`: `TypeBasedGenerator.v`, derived `Arbitrary` for `Color` and `Tree`, and
  `Arbitrary Int` for keys and values.
-/

namespace RBT.Strategies
open Plausible RBT Color Tree Etna

deriving instance Arbitrary for Color
deriving instance Arbitrary for Tree

/-! Shrinking (`--shrink`): `Tree` is the strategies' input type passed to `forAll` (the key
and value arguments are `Int`, which has Plausible's instance); its derived shrinker needs
`Color`'s. -/
deriving instance Shrinkable for Color
deriving instance Shrinkable for Tree

/-! The generator-only correct insert: a copy of the base code of `Impl.lean`'s `blacken`,
`balance`, `ins` and `insert`, not subject to mutation, as in the port's campaign. -/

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

private def genInsert (key val : Int) (t : Tree) : Tree := genBlacken (genIns key val t)

def genZ : Gen Int := Gen.choose Int (-20) 20 (by omega)

def genKvs : Nat → Gen (List (Int × Int))
  | 0 => pure []
  | s + 1 => do
    let k ← genZ
    let v ← Arbitrary.arbitrary
    let kvs ← genKvs s
    pure ((k, v) :: kvs)

def genTree (maxSz : Nat) (h : 1 ≤ maxSz := by omega) : Gen Tree := do
  let sz ← Gen.choose Nat 1 maxSz h
  let kvs ← genKvs sz
  pure (kvs.foldr (fun (k, v) t => genInsert k v t) E)

def bespoke : Strategy Tree := ⟨"bespoke", genTree 20⟩
def typeBased : Strategy Tree := ⟨"typeBased", Arbitrary.arbitrary⟩

def strategies : List (Strategy Tree) := [bespoke, typeBased]

/-- The property tests of `p` (the active code's: `Spec.props`), under one strategy. (`bespoke` draws keys from `genZ` =
`[-20, 20]`, `typeBased` from `Arbitrary Int`, matching the Coq strategies.) -/
def tests (s : Strategy Tree) (p : Props) : List (String × Test) :=
  let gT := s.gen
  let gK : Gen Int := if s.name == "bespoke" then genZ else Arbitrary.arbitrary
  let gV : Gen Int := Arbitrary.arbitrary
  [("InsertValid", forAll gT fun t => forAll gK fun k => forAll gV fun v =>
      check (p.InsertValid t k v)),
   ("DeleteValid", forAll gT fun t => forAll gK fun k => check (p.DeleteValid t k)),
   ("InsertPost", forAll gT fun t => forAll gK fun k => forAll gK fun k' => forAll gV fun v =>
      check (p.InsertPost t k k' v)),
   ("DeletePost", forAll gT fun t => forAll gK fun k => forAll gK fun k' =>
      check (p.DeletePost t k k')),
   ("InsertModel", forAll gT fun t => forAll gK fun k => forAll gV fun v =>
      check (p.InsertModel t k v)),
   ("DeleteModel", forAll gT fun t => forAll gK fun k => check (p.DeleteModel t k)),
   ("InsertInsert", forAll gT fun t => forAll gK fun k => forAll gK fun k' =>
      forAll gV fun v => forAll gV fun v' => check (p.InsertInsert t k k' v v')),
   ("InsertDelete", forAll gT fun t => forAll gK fun k => forAll gK fun k' =>
      forAll gV fun v => check (p.InsertDelete t k k' v)),
   ("DeleteInsert", forAll gT fun t => forAll gK fun k => forAll gK fun k' =>
      forAll gV fun v' => check (p.DeleteInsert t k k' v')),
   ("DeleteDelete", forAll gT fun t => forAll gK fun k => forAll gK fun k' =>
      check (p.DeleteDelete t k k'))]

end RBT.Strategies
