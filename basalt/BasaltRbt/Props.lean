import Basalt.PBT.Property
import EtnaLean.Runner
import EtnaLean.RBT.Props
import BasaltRbt.Gen
/-!
# ETNA RBT: the workload's properties as Basalt properties

`tests gT p size` is `EtnaLean/RBT/Strategies.lean`'s `tests` for the `bespoke` strategy with Basalt
in place of Plausible: each property draws its arguments in its argument order, the trees from `gT`,
every key from `[keyLo, keyHi] = [-20, 20]` (`genZ`) and every value from `[-size, size]` (as
Plausible's `Arbitrary Int` does at size `size`), then evaluates the workload's property `p.X`:
`none` is `assume false` (a discard), `some b` is `check b`. A failure's message is the JSON array
of the inputs' `repr`s, in argument order, written as `Etna.runMain` writes its `counterexample`.
-/

namespace BasaltRbt
open RBT Basalt.PBT

/-- A Basalt tree generator, usable at any interpretation. -/
abbrev TreeGen := (G : Type → Type) → [Gen G] → G Tree

/-- A strategy: a named tree generator. -/
structure Strategy where
  name : String
  gen : TreeGen

def basaltDirect : Strategy := ⟨"basaltDirect", fun _ _ => Tree.genDirect⟩
def basaltByInsertion : Strategy := ⟨"basaltByInsertion", fun _ _ => Tree.genByInsertion 20⟩

def strategies : List Strategy := [basaltDirect, basaltByInsertion]

/-- The property's result as a Basalt test: `none` discards, `some b` checks `b`. -/
def verdict [Gen G] (r : Option Bool) (inputs : Unit → List String) : PropM G Unit :=
  match r with
  | none => assume false
  | some b => check b ⟨fun _ => "[" ++ ", ".intercalate ((inputs ()).map Etna.jsonStr) ++ "]"⟩

/-- The property tests of one variant's properties `p`, under the tree generator `gT`. -/
def tests (gT : TreeGen) (p : Props) (size : Nat) : List (String × Property) :=
  let r {α : Type} [Repr α] (x : α) : String := reprStr x
  let gK {G : Type → Type} [Gen G] : G Int := chooseInt keyLo keyHi (by decide)
  let gV {G : Type → Type} [Gen G] : G Int := chooseInt (-(size : Int)) size (by omega)
  [("InsertValid", fun G _ => do
      let t ← generate (gT G); let k ← generate gK; let v ← generate gV
      verdict (p.InsertValid t k v) fun _ => [r t, r k, r v]),
   ("DeleteValid", fun G _ => do
      let t ← generate (gT G); let k ← generate gK
      verdict (p.DeleteValid t k) fun _ => [r t, r k]),
   ("InsertPost", fun G _ => do
      let t ← generate (gT G); let k ← generate gK; let k' ← generate gK; let v ← generate gV
      verdict (p.InsertPost t k k' v) fun _ => [r t, r k, r k', r v]),
   ("DeletePost", fun G _ => do
      let t ← generate (gT G); let k ← generate gK; let k' ← generate gK
      verdict (p.DeletePost t k k') fun _ => [r t, r k, r k']),
   ("InsertModel", fun G _ => do
      let t ← generate (gT G); let k ← generate gK; let v ← generate gV
      verdict (p.InsertModel t k v) fun _ => [r t, r k, r v]),
   ("DeleteModel", fun G _ => do
      let t ← generate (gT G); let k ← generate gK
      verdict (p.DeleteModel t k) fun _ => [r t, r k]),
   ("InsertInsert", fun G _ => do
      let t ← generate (gT G); let k ← generate gK; let k' ← generate gK
      let v ← generate gV; let v' ← generate gV
      verdict (p.InsertInsert t k k' v v') fun _ => [r t, r k, r k', r v, r v']),
   ("InsertDelete", fun G _ => do
      let t ← generate (gT G); let k ← generate gK; let k' ← generate gK; let v ← generate gV
      verdict (p.InsertDelete t k k' v) fun _ => [r t, r k, r k', r v]),
   ("DeleteInsert", fun G _ => do
      let t ← generate (gT G); let k ← generate gK; let k' ← generate gK; let v' ← generate gV
      verdict (p.DeleteInsert t k k' v') fun _ => [r t, r k, r k', r v']),
   ("DeleteDelete", fun G _ => do
      let t ← generate (gT G); let k ← generate gK; let k' ← generate gK
      verdict (p.DeleteDelete t k k') fun _ => [r t, r k, r k'])]

end BasaltRbt
