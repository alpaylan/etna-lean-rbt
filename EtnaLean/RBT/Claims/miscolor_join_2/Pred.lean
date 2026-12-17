import EtnaLean.RBT.Variants.Sb_miscolor_join_2
import EtnaLean.RBT.Variants.SpecSb_miscolor_join_2
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/miscolor_join_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/miscolor_join_2/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_miscolor_join_2`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.miscolor_join_2
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_miscolor_join_2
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

/-- True if `t` has a red root. -/
def isRed : Tree → Bool
  | T R _ _ _ _ => true
  | _ => false

/-- True if `t`'s right spine contains a red node, or a black node on the right spine has a red
left child. -/
def hasRedNearRightSpine : Tree → Bool
  | E => false
  | T R _ _ _ _ => true
  | T B a _ _ b => isRed a || hasRedNearRightSpine b

/-- True if `t`'s left spine contains a red node, or a black node on the left spine has a red
right child. -/
def hasRedNearLeftSpine : Tree → Bool
  | E => false
  | T R _ _ _ _ => true
  | T B c _ _ d => isRed d || hasRedNearLeftSpine c

/-- The topmost black node on `t`'s right spine, skipping a red root if present. -/
def topBlackRight : Tree → Tree
  | T R _ _ _ b => b
  | t => t

/-- The topmost black node on `t`'s left spine, skipping a red root if present. -/
def topBlackLeft : Tree → Tree
  | T R c _ _ _ => c
  | t => t

/-- True if `l` and `r` both have a black node on their facing inner spines (right spine of `l`,
left spine of `r`) with a red node near those inner spines strictly below that topmost black pair. -/
def hasInnerRedBelowBlack (l r : Tree) : Bool :=
  match topBlackRight l, topBlackLeft r with
  | T B _ _ _ b, T B c _ _ _ => hasRedNearRightSpine b || hasRedNearLeftSpine c
  | _, _ => false

/-- True if the inner grandchildren `(b, c)` of a root with two black children either contain a
deeper black pair with a red node below it, or have a red root on one side together with another
red node near the remaining facing spines. -/
def innerPairFails (b c : Tree) : Bool :=
  match b, c with
  | T R _ _ _ b_r, _ => hasRedNearRightSpine b_r || hasRedNearLeftSpine c
  | _, T R c_l _ _ _ => hasRedNearRightSpine b || hasRedNearLeftSpine c_l
  | T B _ _ _ b_r, T B c_l _ _ _ => hasRedNearRightSpine b_r || hasRedNearLeftSpine c_l
  | _, _ => false

/-- True if deleting the root key of `T _ l k _ r` fails `DeleteValid`. -/
def failsAtRoot (l r : Tree) : Bool :=
  match l, r with
  | T B a _ _ b, T B c _ _ d =>
    let innerRed := hasRedNearRightSpine b || hasRedNearLeftSpine c
    let outerRed := isRed a || isRed d
    (outerRed && innerRed) || innerPairFails b c
  | _, _ => hasInnerRedBelowBlack l r

/-- Search a proper subtree of `x.t` for `k` and check `hasInnerRedBelowBlack` on its children. -/
def failsBelowRoot (k : Int) : Tree → Bool
  | E => false
  | T _ l y _ r =>
    if k < y then failsBelowRoot k l
    else if y < k then failsBelowRoot k r
    else hasInnerRedBelowBlack l r

/-- b(x): `x.k` occurs in `x.t` and its children trigger the miscolored black-black join without
the top-level `blacken` masking the invariant violation. -/
def member (x : Input) : Bool :=
  match x.t with
  | E => false
  | T _ l y _ r =>
    if x.k < y then failsBelowRoot x.k l
    else if y < x.k then failsBelowRoot x.k r
    else failsAtRoot l r


end RBT.Claims.miscolor_join_2
