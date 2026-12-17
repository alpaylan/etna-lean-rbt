import EtnaLean.RBT.Variants.Sb_miscolor_balRight
import EtnaLean.RBT.Variants.SpecSb_miscolor_balRight
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/miscolor_balRight: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/miscolor_balRight/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_miscolor_balRight`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.miscolor_balRight
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_miscolor_balRight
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

/-- True when `t` is a black node whose both children have black-or-empty roots. -/
def allBlackNode : Tree → Bool
  | T B l _ _ r => blackRoot l && blackRoot r
  | _ => false

/-- True when every node on the right spine of `t` is black and has a black-or-empty left child. -/
def blackRightSpine : Tree → Bool
  | E => true
  | T B l _ _ r => blackRoot l && blackRightSpine r
  | T R _ _ _ _ => false

/-- True when every node on the left spine of `t` is black and has a black-or-empty right child. -/
def blackLeftSpine : Tree → Bool
  | E => true
  | T B l _ _ r => blackRoot r && blackLeftSpine l
  | T R _ _ _ _ => false

/-- True when `t` is a red node whose right child is black. -/
def isRedWithBlackRight : Tree → Bool
  | T R _ _ _ (T B _ _ _ _) => true
  | _ => false

/-- True when `t` is a black subtree containing `k` such that every node on the BST path to `k`
is black, every sibling off that path is an `allBlackNode`, and the node holding `k` has a
`blackRightSpine` on its left and a `blackLeftSpine` on its right. -/
def blackDeficitPath (k : Int) : Tree → Bool
  | T B l y _ r =>
    if k < y then allBlackNode r && blackDeficitPath k l
    else if y < k then allBlackNode l && blackDeficitPath k r
    else blackRightSpine l && blackLeftSpine r
  | _ => false

/-- True when the BST search path for `k` in `t` steps right at some node with a red left child
(whose right child is black) into a right subtree satisfying `blackDeficitPath k r`. -/
def hitsRedLeftSibling (k : Int) : Tree → Bool
  | E => false
  | T _ l y _ r =>
    if k < y then hitsRedLeftSibling k l
    else if y < k then
      (isRedWithBlackRight l && blackDeficitPath k r) || hitsRedLeftSibling k r
    else false

/-- b(x): deleting `x.k` from `x.t` turns right past a red left sibling (with a black right
child) into a black subtree where no red node along the search path, its siblings/nephews, or
the inner spines at `x.k` can absorb the black-height deficit. -/
def member (x : Input) : Bool :=
  hitsRedLeftSibling x.k x.t


end RBT.Claims.miscolor_balRight
