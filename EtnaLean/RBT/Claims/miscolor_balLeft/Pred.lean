import EtnaLean.RBT.Variants.Sb_miscolor_balLeft
import EtnaLean.RBT.Variants.SpecSb_miscolor_balLeft
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/miscolor_balLeft: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/miscolor_balLeft/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_miscolor_balLeft`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.miscolor_balLeft
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_miscolor_balLeft
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop :=
  Holds (prop_DeleteValid x.t x.k)
end

section
open RBT.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop :=
  Holds (prop_DeleteValid x.t x.k)
end

/-! ## The blind predicate (verbatim) -/

/-- `t` has a red root. -/
def isRedRoot : Tree → Bool
  | T R _ _ _ _ => true
  | _ => false

/-- `t` is a black node whose both children are black-rooted (a 2-node: no red children). -/
def isBlackTwoNode : Tree → Bool
  | T B a _ _ b => blackRoot a && blackRoot b
  | _ => false

/-- Every node on `t`'s right spine is black and has a black-rooted left child. -/
def allBlackRightSpine : Tree → Bool
  | E => true
  | T B a _ _ b => blackRoot a && allBlackRightSpine b
  | T R _ _ _ _ => false

/-- Every node on `t`'s left spine is black and has a black-rooted right child. -/
def allBlackLeftSpine : Tree → Bool
  | E => true
  | T B c _ _ d => blackRoot d && allBlackLeftSpine c
  | T R _ _ _ _ => false

/-- `k` is in black subtree `t`, every node on `k`'s search path in `t` is black with a
black 2-node off-path sibling, and `k`'s two subtrees have all-black inner spines with
black-rooted outer children (no nearby red node can absorb the black-height deficit). -/
def hasBlackDeficitPath (k : Int) : Tree → Bool
  | T B l y _ r =>
    if k < y then isBlackTwoNode r && hasBlackDeficitPath k l
    else if y < k then isBlackTwoNode l && hasBlackDeficitPath k r
    else allBlackRightSpine l && allBlackLeftSpine r
  | _ => false

/-- Along `k`'s search path in `t`, some node branches left (`k < y`) into a black left
subtree satisfying `hasBlackDeficitPath k` while its right sibling is red. -/
def hasLeftRedSiblingTrigger (k : Int) : Tree → Bool
  | E => false
  | T _ l y _ r =>
    if k < y then
      (isRedRoot r && hasBlackDeficitPath k l) || hasLeftRedSiblingTrigger k l
    else if y < k then
      hasLeftRedSiblingTrigger k r
    else
      false

/-- b(x): `k` lies inside a black left subtree that has no nearby red node to absorb
a black-height deficit, beneath a node on `k`'s search path whose right child is red. -/
def member (x : Input) : Bool :=
  hasLeftRedSiblingTrigger x.k x.t


end RBT.Claims.miscolor_balLeft
