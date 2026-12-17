import EtnaLean.RBT.Variants.Sb_no_balance_insert_1
import EtnaLean.RBT.Variants.SpecSb_no_balance_insert_1
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/no_balance_insert_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/no_balance_insert_1/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_no_balance_insert_1`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.no_balance_insert_1
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  v : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_no_balance_insert_1
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop :=
  Holds (prop_InsertValid x.t x.k x.v)
end

section
open RBT.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop :=
  Holds (prop_InsertValid x.t x.k x.v)
end

/-! ## The blind predicate (verbatim) -/

/-- Starting at `t`, the BST search path for `k` reaches an empty leaf `E` via zero or more
alternating steps: descending right from a black node into a red child, then left or right
from that red child. -/
def endsInBlackRightRedChain (k : Int) : Tree → Bool
  | E => true
  | T B _ y _ (T R rl ry _ rr) =>
    if y < k then
      if k < ry then endsInBlackRightRedChain k rl
      else if ry < k then endsInBlackRightRedChain k rr
      else false
    else false
  | _ => false

/-- `t` is a black node where `k` descends left into a red child, steps left or right from that
red child, and finishes with `endsInBlackRightRedChain`. -/
def triggersAtNode (k : Int) : Tree → Bool
  | T B (T R ll ly _ lr) y _ _ =>
    if k < y then
      if k < ly then endsInBlackRightRedChain k ll
      else if ly < k then endsInBlackRightRedChain k lr
      else false
    else false
  | _ => false

/-- Along the BST search path for `k` in `t`, some node satisfies `triggersAtNode`. -/
def pathTriggers (k : Int) : Tree → Bool
  | E => false
  | t@(T _ l y _ r) =>
    triggersAtNode k t ||
      if k < y then pathTriggers k l
      else if y < k then pathTriggers k r
      else false

/-- `b(x)`: `k` is a new key whose BST search path in `t` ends in a left-step from a black node
into a red child, followed by zero or more alternating `(B, right) -> (R, left|right)` steps to
an empty leaf `E`. -/
def member (x : Input) : Bool :=
  pathTriggers x.k x.t


end RBT.Claims.no_balance_insert_1
