import EtnaLean.RBT.Base
/-!
# ETNA RBT: the properties of one variant, as a record

`Spec.lean` instantiates this for the active code (`Spec.props`); the strategies' property
tests take it as an argument.
-/

namespace RBT

structure Props where
  InsertValid : Tree → Int → Int → Option Bool
  DeleteValid : Tree → Int → Option Bool
  InsertPost : Tree → Int → Int → Int → Option Bool
  DeletePost : Tree → Int → Int → Option Bool
  InsertModel : Tree → Int → Int → Option Bool
  DeleteModel : Tree → Int → Option Bool
  InsertInsert : Tree → Int → Int → Int → Int → Option Bool
  InsertDelete : Tree → Int → Int → Int → Option Bool
  DeleteInsert : Tree → Int → Int → Int → Option Bool
  DeleteDelete : Tree → Int → Int → Option Bool

end RBT
