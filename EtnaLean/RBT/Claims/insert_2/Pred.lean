import EtnaLean.RBT.Variants.Sb_insert_2
import EtnaLean.RBT.Variants.SpecSb_insert_2
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/insert_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/insert_2/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_insert_2`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.insert_2
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  v : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_insert_2
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop :=
  (∀ k2, Holds (prop_InsertPost x.t x.k k2 x.v)) ∧ Holds (prop_InsertModel x.t x.k x.v)
end

section
open RBT.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop :=
  (∀ k2, Holds (prop_InsertPost x.t x.k k2 x.v)) ∧ Holds (prop_InsertModel x.t x.k x.v)
end

/-! ## The blind predicate (verbatim) -/

/-- The `(key, value)` bindings along the left spine of `t`, from root to leftmost node. -/
def leftSpine : Tree → List (Int × Int)
  | E => []
  | T _ l k v _ => (k, v) :: leftSpine l

/-- The node `(y, vy)` on the left spine of `t` where a BST search for `k` first turns right:
the highest left-spine node with `y ≤ k`, provided `y < k`. -/
def rightTurnNode (t : Tree) (k : Int) : Option (Int × Int) :=
  match (leftSpine t).find? (fun p => decide (p.1 ≤ k)) with
  | some (y, vy) => if y < k then some (y, vy) else none
  | none => none

/-- Whether `(k, v)` already appears as a binding in `t`. -/
def hasBinding (t : Tree) (k v : Int) : Bool :=
  decide ((k, v) ∈ toList t)

/-- `member x` holds when a BST search for `x.k` in `x.t` must turn right at some left-spine
node `(y, vy)`, and either `vy ≠ x.v` or `(x.k, x.v)` is not already bound in `x.t`. -/
def member (x : Input) : Bool :=
  match rightTurnNode x.t x.k with
  | none => false
  | some (_, vy) => decide (vy ≠ x.v) || !(hasBinding x.t x.k x.v)


end RBT.Claims.insert_2
