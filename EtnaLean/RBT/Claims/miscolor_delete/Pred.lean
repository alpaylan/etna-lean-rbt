import EtnaLean.RBT.Variants.Sb_miscolor_delete
import EtnaLean.RBT.Variants.SpecSb_miscolor_delete
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/miscolor_delete: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/miscolor_delete/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_miscolor_delete`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.miscolor_delete
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_miscolor_delete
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

/-- Is the root of `t` red? -/
def isRed : Tree → Bool
  | T R _ _ _ _ => true
  | _ => false

/-- Does the root of `t` have a red child? -/
def hasRedChild : Tree → Bool
  | T _ l _ _ r => isRed l || isRed r
  | E => false

/-- Is there a red node on or immediately adjacent to (as a left child of) the right spine of `t`? -/
def redNearRightSpine : Tree → Bool
  | E => false
  | T R _ _ _ _ => true
  | T B l _ _ r => isRed l || redNearRightSpine r

/-- Is there a red node on or immediately adjacent to (as a right child of) the left spine of `t`? -/
def redNearLeftSpine : Tree → Bool
  | E => false
  | T R _ _ _ _ => true
  | T B l _ _ r => isRed r || redNearLeftSpine l

/-- Does searching for `k` in a non-empty subtree `t` either miss `k` (reach `E`) or
encounter a red node in `k`'s static neighborhood: on the search path below `t`, as a
sibling or sibling's child along that path, or on/adjacent to the inner spines below `k`? -/
def missOrRedAlongPath (k : Int) : Tree → Bool
  | E => false
  | T _ l y _ r =>
    if k < y then
      match l with
      | T B _ _ _ _ => isRed r || hasRedChild r || missOrRedAlongPath k l
      | _ => true
    else if y < k then
      match r with
      | T B _ _ _ _ => isRed l || hasRedChild l || missOrRedAlongPath k r
      | _ => true
    else
      redNearRightSpine l || redNearLeftSpine r

/-- `b(x)`: `x.t` has a black root with at least one red child, and either both children
are red, or (when one child is red and the other is empty) `x.k` is absent from `x.t`, or
(when one child is red and the other is black) `x.k` hits a neighborhood with a red node
or misses its target subtree, or equals the root key with a red node on/adjacent to the
inner spines below the root's children. -/
def member (x : Input) : Bool :=
  match x.t with
  | T B (T R _ _ _ _) _ _ (T R _ _ _ _) => true
  | T B (T R E lx _ E) y _ E => x.k != lx && x.k != y
  | T B E y _ (T R E rx _ E) => x.k != rx && x.k != y
  | T B (l@(T R ll _ _ lr)) y _ (r@(T B _ _ _ _)) =>
    if x.k < y then missOrRedAlongPath x.k l
    else if y < x.k then hasRedChild ll || missOrRedAlongPath x.k r
    else redNearRightSpine lr || redNearLeftSpine r
  | T B (l@(T B _ _ _ _)) y _ (r@(T R rl _ _ rr)) =>
    if y < x.k then missOrRedAlongPath x.k r
    else if x.k < y then hasRedChild rr || missOrRedAlongPath x.k l
    else redNearRightSpine l || redNearLeftSpine rl
  | _ => false


end RBT.Claims.miscolor_delete
