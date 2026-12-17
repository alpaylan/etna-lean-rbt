import EtnaLean.RBT.Variants.Sb_miscolor_join_1
import EtnaLean.RBT.Variants.SpecSb_miscolor_join_1
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/miscolor_join_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/miscolor_join_1/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_miscolor_join_1`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.miscolor_join_1
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_miscolor_join_1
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

/-- True iff `t` has a red root. -/
def isRed : Tree → Bool
  | T R _ _ _ _ => true
  | _ => false

/-- True iff some node on the right spine of `t` is red or has a red child. -/
def hasRedTouchingRightSpine : Tree → Bool
  | E => false
  | T R _ _ _ _ => true
  | T B l _ _ r => isRed l || hasRedTouchingRightSpine r

/-- True iff some node on the left spine of `t` is red or has a red child. -/
def hasRedTouchingLeftSpine : Tree → Bool
  | E => false
  | T R _ _ _ _ => true
  | T B l _ _ r => isRed r || hasRedTouchingLeftSpine l

/-- Pairs `(bh, redBelow)` for every red node on the right spine of `t`, where `bh` is its
black height (counting `E` as 1, matching `blackHeightGo`) and `redBelow` holds iff its right
child has a red node touching its right spine. -/
def rightSpineReds : Tree → List (Int × Bool)
  | E => []
  | T R _ _ _ r => ((blackHeightGo r).2, hasRedTouchingRightSpine r) :: rightSpineReds r
  | T B _ _ _ r => rightSpineReds r

/-- Pairs `(bh, redBelow)` for every red node on the left spine of `t`, where `bh` is its
black height (counting `E` as 1, matching `blackHeightGo`) and `redBelow` holds iff its left
child has a red node touching its left spine. -/
def leftSpineReds : Tree → List (Int × Bool)
  | E => []
  | T R l _ _ _ => ((blackHeightGo l).2, hasRedTouchingLeftSpine l) :: leftSpineReds l
  | T B l _ _ _ => leftSpineReds l

/-- True iff the facing spines of `l` (right spine) and `r` (left spine) share a pair of red
nodes at the same black height `h` (strictly below `bh(l)` when `strictBelow` is true) such
that at least one of the two red nodes has another red node touching its facing spine below
`h`. -/
def hasFacingRedPair (strictBelow : Bool) (l r : Tree) : Bool :=
  let topBH := (blackHeightGo l).2
  let rs := rightSpineReds l
  let ls := leftSpineReds r
  rs.any fun (h1, b1) =>
    ls.any fun (h2, b2) =>
      decide (h1 = h2) && (b1 || b2) && (!strictBelow || decide (h1 < topBH))

/-- Locate `k` in the BST `t`, tracking whether the current node is the root of `t`; when `k`
is found, check `hasFacingRedPair` on its left and right subtrees. -/
def checkAtKey (isRoot : Bool) (k : Int) : Tree → Bool
  | E => false
  | T _ l y _ r =>
    if k < y then checkAtKey false k l
    else if y < k then checkAtKey false k r
    else hasFacingRedPair isRoot l r

/-- b(x): `k` occurs in `t` at a node `u = T _ l k _ r` whose facing spines (`l`'s right spine
and `r`'s left spine) contain a pair of red nodes at the same black height `h` (strictly below
`bh(l)` if `u` is the root of `t`) with another red node touching the facing spine below `h`. -/
def member (x : Input) : Bool :=
  checkAtKey true x.k x.t


end RBT.Claims.miscolor_join_1
