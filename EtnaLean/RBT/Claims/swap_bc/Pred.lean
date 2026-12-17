import EtnaLean.RBT.Variants.Sb_swap_bc
import EtnaLean.RBT.Variants.SpecSb_swap_bc
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/swap_bc: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/swap_bc/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_swap_bc`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.swap_bc
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  v : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_swap_bc
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop :=
  Holds (prop_InsertValid x.t x.k x.v) ∧ (∀ k2, Holds (prop_InsertPost x.t x.k k2 x.v)) ∧
    Holds (prop_InsertModel x.t x.k x.v)
end

section
open RBT.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop :=
  Holds (prop_InsertValid x.t x.k x.v) ∧ (∀ k2, Holds (prop_InsertPost x.t x.k k2 x.v)) ∧
    Holds (prop_InsertModel x.t x.k x.v)
end

/-! ## The blind predicate (verbatim) -/

/-- True when the tree is not empty (`E`). -/
def nonEmpty : Tree → Bool
  | E => false
  | T _ _ _ _ _ => true

/-- True when the BST search path for `k` in `t` misses `k` (reaches `E`) through
strictly alternating node colors, starting with black if `expectBlack` is `true`
(`(B, R)*`) or red if `expectBlack` is `false` (`R, (B, R)*`). -/
def alternatingPath (k : Int) (expectBlack : Bool) : Tree → Bool
  | E => expectBlack
  | T B l x _ r =>
    expectBlack &&
      if k < x then alternatingPath k false l
      else if x < k then alternatingPath k false r
      else false
  | T R l x _ r =>
    !expectBlack &&
      if k < x then alternatingPath k true l
      else if x < k then alternatingPath k true r
      else false

/-- True when `t` is a black node whose BST search path for `k` goes right to a red child
and then left into a non-empty subtree whose remaining search path to `E` strictly
alternates black and red nodes `(B, R)+`. -/
def isBadRLNode (k : Int) : Tree → Bool
  | T B _ x _ (T R l z _ _) =>
    decide (x < k) && decide (k < z) && nonEmpty l && alternatingPath k true l
  | _ => false

/-- True when the BST search path for `k` in `t` passes through a node satisfying
`isBadRLNode`. -/
def hasBadRLOnPath (k : Int) : Tree → Bool
  | E => false
  | T c l x vx r =>
    isBadRLNode k (T c l x vx r) ||
      if k < x then hasBadRLOnPath k l
      else if x < k then hasBadRLOnPath k r
      else false

/-- `b(x)`: the BST search path for `x.k` in `x.t` contains a black-to-red right-then-left
turn into a non-empty subtree whose remaining search path to `E` strictly alternates
black and red nodes `(B, R)+`. -/
def member (x : Input) : Bool :=
  hasBadRLOnPath x.k x.t


end RBT.Claims.swap_bc
