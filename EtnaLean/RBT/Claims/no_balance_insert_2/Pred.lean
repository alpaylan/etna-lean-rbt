import EtnaLean.RBT.Variants.Sb_no_balance_insert_2
import EtnaLean.RBT.Variants.SpecSb_no_balance_insert_2
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/no_balance_insert_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/no_balance_insert_2/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_no_balance_insert_2`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.no_balance_insert_2
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  v : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_no_balance_insert_2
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

/-- From a black-rooted subtree `t`, the BST search path for `k` reaches an empty leaf `E` via
zero or more pairs of (black node where `k` steps left into a red child, then that red child where
`k` steps left or right). -/
def leftRedChain (k : Int) : Tree → Bool
  | E => true
  | T B (T R rl ry _ rr) y _ _ =>
    if k < y then
      if k < ry then leftRedChain k rl
      else if ry < k then leftRedChain k rr
      else false
    else false
  | _ => false

/-- Along the BST search path for `k` in `t`, some black node steps right into a red child from
which the remaining search path to an empty leaf `E` is a `leftRedChain`. -/
def hitsRightRedSpine (k : Int) : Tree → Bool
  | E => false
  | T R l y _ r =>
    if k < y then hitsRightRedSpine k l
    else if y < k then hitsRightRedSpine k r
    else false
  | T B l y _ (T R rl ry _ rr) =>
    if k < y then hitsRightRedSpine k l
    else if y < k then
      if k < ry then leftRedChain k rl || hitsRightRedSpine k rl
      else if ry < k then leftRedChain k rr || hitsRightRedSpine k rr
      else false
    else false
  | T B l y _ r =>
    if k < y then hitsRightRedSpine k l
    else if y < k then hitsRightRedSpine k r
    else false

/-- `k` is not in `t`, and along `k`'s BST search path in `t` there is a black node where `k`
steps right into a red child followed by a `leftRedChain` to an empty leaf `E`. -/
def member (x : Input) : Bool :=
  hitsRightRedSpine x.k x.t


end RBT.Claims.no_balance_insert_2
