# rbt-lean — Injected Bugs

Red-Black Tree property-based testing workload (Lean 4 port of ETNA's RBT; github.com/jwshii/etna workloads/Coq/RBT).

Total mutations: 15

## Bug Index

| # | Variant | Name | Location | Injection | Fix Commit |
|---|---------|------|----------|-----------|------------|
| 1 | `delete_4` | `delete_4` | `EtnaLean/RBT/Impl.lean:183` | `marauders` | — |
| 2 | `delete_5` | `delete_5` | `EtnaLean/RBT/Impl.lean:189` | `marauders` | — |
| 3 | `insert_1` | `insert_1` | `EtnaLean/RBT/Impl.lean:68` | `marauders` | — |
| 4 | `insert_2` | `insert_2` | `EtnaLean/RBT/Impl.lean:72` | `marauders` | — |
| 5 | `insert_3` | `insert_3` | `EtnaLean/RBT/Impl.lean:77` | `marauders` | — |
| 6 | `miscolor_balLeft` | `miscolor_balLeft` | `EtnaLean/RBT/Impl.lean:110` | `marauders` | — |
| 7 | `miscolor_balRight` | `miscolor_balRight` | `EtnaLean/RBT/Impl.lean:126` | `marauders` | — |
| 8 | `miscolor_delete` | `miscolor_delete` | `EtnaLean/RBT/Impl.lean:225` | `marauders` | — |
| 9 | `miscolor_insert` | `miscolor_insert` | `EtnaLean/RBT/Impl.lean:58` | `marauders` | — |
| 10 | `miscolor_join_1` | `miscolor_join_1` | `EtnaLean/RBT/Impl.lean:145` | `marauders` | — |
| 11 | `miscolor_join_2` | `miscolor_join_2` | `EtnaLean/RBT/Impl.lean:157` | `marauders` | — |
| 12 | `no_balance_insert_1` | `no_balance_insert_1` | `EtnaLean/RBT/Impl.lean:83` | `marauders` | — |
| 13 | `no_balance_insert_2` | `no_balance_insert_2` | `EtnaLean/RBT/Impl.lean:89` | `marauders` | — |
| 14 | `swap_bc` | `swap_bc` | `EtnaLean/RBT/Impl.lean:46` | `marauders` | — |
| 15 | `swap_cd` | `swap_cd` | `EtnaLean/RBT/Impl.lean:38` | `marauders` | — |

## Property Mapping

| Variant | Property | Witness(es) |
|---------|----------|-------------|
| `delete_4` | `DeletePost` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-5) 0 (RBT.Tree.E)) 0 -5)` |
| `delete_4` | `DeleteModel` | `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1)` |
| `delete_4` | `InsertDelete` | `(RBT.Tree.E 0 1 0)` |
| `delete_4` | `DeleteInsert` | `(RBT.Tree.E 0 1 0)` |
| `delete_4` | `DeleteDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.E)) (-16) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) -16 -20)` |
| `delete_5` | `DeletePost` | `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 11 0 (RBT.Tree.E)) 14 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 18 0 (RBT.Tree.E))) 11 11)` |
| `delete_5` | `DeleteModel` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-10) 0 (RBT.Tree.E)) 0 0 (RBT.Tree.E)) -10)` |
| `delete_5` | `InsertDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 6 0 (RBT.Tree.E)) 1 6 0)` |
| `delete_5` | `DeleteInsert` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) -5 -5 0)` |
| `delete_5` | `DeleteDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.E)) (-16) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) -16 -20)` |
| `insert_1` | `InsertPost` | `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-10) 0 (RBT.Tree.E)) 0 -10 0)` |
| `insert_1` | `InsertModel` | `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0)` |
| `insert_1` | `InsertInsert` | `(RBT.Tree.E 0 1 0 0)` |
| `insert_1` | `DeleteInsert` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) -5 -5 0)` |
| `insert_2` | `InsertPost` | `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-10) 0 (RBT.Tree.E)) 0 0 0)` |
| `insert_2` | `InsertModel` | `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0)` |
| `insert_2` | `InsertInsert` | `(RBT.Tree.E 0 1 0 0)` |
| `insert_2` | `InsertDelete` | `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-10) 0 (RBT.Tree.E)) 0 -10 0)` |
| `insert_2` | `DeleteInsert` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 0 1 0)` |
| `insert_3` | `InsertPost` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-6) 0 (RBT.Tree.E)) -6 -6 1)` |
| `insert_3` | `InsertModel` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.E)) -2 1)` |
| `insert_3` | `InsertInsert` | `(RBT.Tree.E -2 -2 0 1)` |
| `insert_3` | `InsertDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-6) 0 (RBT.Tree.E)) -6 -6 1)` |
| `miscolor_balLeft` | `DeleteValid` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-3) 0 (RBT.Tree.E)) 0 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 1 0 (RBT.Tree.E)) 3 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 4 0 (RBT.Tree.E)))) -3)` |
| `miscolor_balLeft` | `DeleteDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-16) 0 (RBT.Tree.E)) (-15) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-13) 0 (RBT.Tree.E)) (-12) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-11) 0 (RBT.Tree.E)))) -11 -16)` |
| `miscolor_balRight` | `DeleteValid` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-9) 0 (RBT.Tree.E)) (-7) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-6) 0 (RBT.Tree.E))) (-5) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E))) -4)` |
| `miscolor_balRight` | `DeleteDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 11 0 (RBT.Tree.E)) 12 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 16 0 (RBT.Tree.E))) 17 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E))) 11 19)` |
| `miscolor_delete` | `DeleteValid` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 1 0 (RBT.Tree.E)) 2 0 (RBT.Tree.E)) 0)` |
| `miscolor_insert` | `InsertValid` | `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0)` |
| `miscolor_insert` | `InsertDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) -5 -5 0)` |
| `miscolor_insert` | `DeleteInsert` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) -5 -5 0)` |
| `miscolor_join_1` | `DeleteValid` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-15) 0 (RBT.Tree.E)) (-13) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-6) 0 (RBT.Tree.E)) (-5) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-3) 0 (RBT.Tree.E))))) (-2) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 3 0 (RBT.Tree.E))) 5 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 6 0 (RBT.Tree.E)))) -2)` |
| `miscolor_join_2` | `DeleteValid` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-2) 0 (RBT.Tree.E))) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E))) -1)` |
| `miscolor_join_2` | `DeleteDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 1 0 (RBT.Tree.E))) 15 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 18 0 (RBT.Tree.E))) 19 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 20 0 (RBT.Tree.E))) 15 20)` |
| `no_balance_insert_1` | `InsertValid` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.E)) -1 0)` |
| `no_balance_insert_1` | `InsertDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-16) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-7) 0 (RBT.Tree.E))) (-3) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.E))) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) -6 0 0)` |
| `no_balance_insert_1` | `DeleteInsert` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E)) (-2) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-1) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)))) 2 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 18 0 (RBT.Tree.E))) 18 1 0)` |
| `no_balance_insert_2` | `InsertValid` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E))) -1 0)` |
| `no_balance_insert_2` | `InsertDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E)) 4 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 9 0 (RBT.Tree.E)) 12 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 15 0 (RBT.Tree.E)) 19 0 (RBT.Tree.E)))) 17 2 0)` |
| `no_balance_insert_2` | `DeleteInsert` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E)) 0 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 1 0 (RBT.Tree.E)) 2 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 3 0 (RBT.Tree.E)) 9 0 (RBT.Tree.E)))) -4 6 0)` |
| `swap_bc` | `InsertValid` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 5 0 (RBT.Tree.E))) 18 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E)))) 4 0)` |
| `swap_bc` | `DeleteValid` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.E)) (-19) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-13) 0 (RBT.Tree.E))) (-3) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.E)) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E)))) -13)` |
| `swap_bc` | `InsertPost` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E)) (-3) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 6 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 7 0 (RBT.Tree.E)))) 1 1 0)` |
| `swap_bc` | `DeletePost` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-12) 0 (RBT.Tree.E)) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 3 0 (RBT.Tree.E)) 5 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 6 0 (RBT.Tree.E))) 8 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 9 0 (RBT.Tree.E)))) 0 3)` |
| `swap_bc` | `InsertModel` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 5 0 (RBT.Tree.E))) 18 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E)))) 4 0)` |
| `swap_bc` | `DeleteModel` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.E)) (-19) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-13) 0 (RBT.Tree.E))) (-3) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.E)) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E)))) -13)` |
| `swap_bc` | `InsertInsert` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E)) (-2) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-1) 0 (RBT.Tree.E)) 1 0 (RBT.Tree.E)) 15 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 20 0 (RBT.Tree.E)))) 1 0 0 0)` |
| `swap_bc` | `InsertDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E)) (-3) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 6 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 7 0 (RBT.Tree.E)))) 1 0 0)` |
| `swap_bc` | `DeleteInsert` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.E)) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E)) 3 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 6 0 (RBT.Tree.E))) 8 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 9 0 (RBT.Tree.E)))) 0 2 0)` |
| `swap_bc` | `DeleteDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-13) 0 (RBT.Tree.E)) (-12) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-11) 0 (RBT.Tree.E))) (-9) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-7) 0 (RBT.Tree.E)) 0 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 1 0 (RBT.Tree.E))) 2 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 3 0 (RBT.Tree.E)))) 0 -11)` |
| `swap_cd` | `InsertValid` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 4 0 (RBT.Tree.E)) 9 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 11 0 (RBT.Tree.E))) 0 0)` |
| `swap_cd` | `DeleteValid` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 2 0 (RBT.Tree.E))) 4 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E))) 19)` |
| `swap_cd` | `InsertPost` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-2) 0 (RBT.Tree.E))) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E)) 12 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E)))) -4 0 0)` |
| `swap_cd` | `DeletePost` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E)) (-3) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.E))) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 5 0 (RBT.Tree.E)) 8 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 20 0 (RBT.Tree.E)))) 20 0)` |
| `swap_cd` | `InsertModel` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 4 0 (RBT.Tree.E)) 9 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 11 0 (RBT.Tree.E))) 0 0)` |
| `swap_cd` | `DeleteModel` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 2 0 (RBT.Tree.E))) 4 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E))) 19)` |
| `swap_cd` | `InsertInsert` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.E)) 2 -1 0 0)` |
| `swap_cd` | `InsertDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-2) 0 (RBT.Tree.E))) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E)) 12 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E)))) -4 0 0)` |
| `swap_cd` | `DeleteInsert` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-3) 0 (RBT.Tree.E)) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E))) 4 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 6 0 (RBT.Tree.E)) 8 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 9 0 (RBT.Tree.E)))) 8 2 0)` |
| `swap_cd` | `DeleteDelete` | `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-9) 0 (RBT.Tree.E)) (-4) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.E))) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 3 0 (RBT.Tree.E)) 13 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 14 0 (RBT.Tree.E)))) 0 3)` |

## Framework Coverage

| Property | bespoke | typeBased | basaltDirect | basaltByInsertion |
|----------|--------:|----------:|-------------:|------------------:|
| `InsertValid` | ✓ | ✓ | ✓ | ✓ |
| `DeleteValid` | ✓ | ✓ | ✓ | ✓ |
| `InsertPost` | ✓ | ✓ | ✓ | ✓ |
| `DeletePost` | ✓ | ✓ | ✓ | ✓ |
| `InsertModel` | ✓ | ✓ | ✓ | ✓ |
| `DeleteModel` | ✓ | ✓ | ✓ | ✓ |
| `InsertInsert` | ✓ | ✓ | ✓ | ✓ |
| `InsertDelete` | ✓ | ✓ | ✓ | ✓ |
| `DeleteInsert` | ✓ | ✓ | ✓ | ✓ |
| `DeleteDelete` | ✓ | ✓ | ✓ | ✓ |

## Bug Details

### 1. unnamed

- **Property**: `InsertValid`, `DeleteValid`, `InsertPost`, `DeletePost`, `InsertModel`, `DeleteModel`, `InsertInsert`, `InsertDelete`, `DeleteInsert`, `DeleteDelete`

### 2. delete_4

- **Variant**: `delete_4`
- **Location**: `EtnaLean/RBT/Impl.lean:183` (inside `RBT.Impl.del`)
- **Property**: `DeletePost`, `DeleteModel`, `InsertDelete`, `DeleteInsert`, `DeleteDelete`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-5) 0 (RBT.Tree.E)) 0 -5)`
  - `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1)`
  - `(RBT.Tree.E 0 1 0)`
  - `(RBT.Tree.E 0 1 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.E)) (-16) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) -16 -20)`
- **Invariant violated**: delete x t must return t's bindings without x; every other binding of t is kept.
- **How the mutation triggers**: In del, the two recursive branches return del x a f' (resp. del x b f') instead of going through delLeft/delRight, so deleting a key that is not at the node drops the node and its whole other subtree (deleting an absent key from a one-node tree returns E).

### 3. delete_5

- **Variant**: `delete_5`
- **Location**: `EtnaLean/RBT/Impl.lean:189` (inside `RBT.Impl.del`)
- **Property**: `DeletePost`, `DeleteModel`, `InsertDelete`, `DeleteInsert`, `DeleteDelete`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 11 0 (RBT.Tree.E)) 14 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 18 0 (RBT.Tree.E))) 11 11)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-10) 0 (RBT.Tree.E)) 0 0 (RBT.Tree.E)) -10)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 6 0 (RBT.Tree.E)) 1 6 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) -5 -5 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.E)) (-16) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) -16 -20)`
- **Invariant violated**: delete x t must return t's bindings without x; every other binding of t is kept.
- **How the mutation triggers**: In del, the two comparisons are swapped: y < x goes to delLeft and x < y to delRight, so a key that is not at the node is searched for in the wrong subtree and is not removed (the rebalancing on the way back can still reshape the tree).

### 4. insert_1

- **Variant**: `insert_1`
- **Location**: `EtnaLean/RBT/Impl.lean:68` (inside `RBT.Impl.ins`)
- **Property**: `InsertPost`, `InsertModel`, `InsertInsert`, `DeleteInsert`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-10) 0 (RBT.Tree.E)) 0 -10 0)`
  - `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0)`
  - `(RBT.Tree.E 0 1 0 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) -5 -5 0)`
- **Invariant violated**: insert x vx t must return t's bindings with x bound to vx (added if absent, updated if present); every other binding of t is kept.
- **How the mutation triggers**: In ins, the non-empty case returns the red singleton T R E x vx E, so inserting into a non-empty tree discards all of its bindings.

### 5. insert_2

- **Variant**: `insert_2`
- **Location**: `EtnaLean/RBT/Impl.lean:72` (inside `RBT.Impl.ins`)
- **Property**: `InsertPost`, `InsertModel`, `InsertInsert`, `InsertDelete`, `DeleteInsert`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-10) 0 (RBT.Tree.E)) 0 0 0)`
  - `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0)`
  - `(RBT.Tree.E 0 1 0 0)`
  - `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-10) 0 (RBT.Tree.E)) 0 -10 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 0 1 0)`
- **Invariant violated**: insert x vx t must return t's bindings with x bound to vx (added if absent, updated if present); every other binding of t is kept.
- **How the mutation triggers**: In ins, the y < x branch is missing: whenever x is not below the node's key y, the node is rebuilt as T rb a y vx b, so a key greater than y is never inserted into the right subtree; instead y gets the new value and the new key is lost.

### 6. insert_3

- **Variant**: `insert_3`
- **Location**: `EtnaLean/RBT/Impl.lean:77` (inside `RBT.Impl.ins`)
- **Property**: `InsertPost`, `InsertModel`, `InsertInsert`, `InsertDelete`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-6) 0 (RBT.Tree.E)) -6 -6 1)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.E)) -2 1)`
  - `(RBT.Tree.E -2 -2 0 1)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-6) 0 (RBT.Tree.E)) -6 -6 1)`
- **Invariant violated**: insert x vx t must return t's bindings with x bound to vx (added if absent, updated if present); every other binding of t is kept.
- **How the mutation triggers**: In ins, the equal-key case returns T rb a y vy b, keeping the old value vy instead of vx, so inserting a key that is already present does not update its value.

### 7. miscolor_balLeft

- **Variant**: `miscolor_balLeft`
- **Location**: `EtnaLean/RBT/Impl.lean:110` (inside `RBT.Impl.balLeft`)
- **Property**: `DeleteValid`, `DeleteDelete`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-3) 0 (RBT.Tree.E)) 0 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 1 0 (RBT.Tree.E)) 3 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 4 0 (RBT.Tree.E)))) -3)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-16) 0 (RBT.Tree.E)) (-15) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-13) 0 (RBT.Tree.E)) (-12) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-11) 0 (RBT.Tree.E)))) -11 -16)`
- **Invariant violated**: delete must return a valid red-black tree (a red-black tree has the BST order, a black root, no red node with a red child, and the same number of black nodes on every root-to-leaf path) with the bindings of the input minus the deleted key.
- **How the mutation triggers**: In balLeft's case of a red right sibling T R (T B a y vy b) z vz c, c is passed to balance without being reddened (the original binds c' := redden c), so c keeps one black node too many and the rebuilt right subtree has unequal black heights; reached when a deletion from a left subtree needs this rebalancing case.

### 8. miscolor_balRight

- **Variant**: `miscolor_balRight`
- **Location**: `EtnaLean/RBT/Impl.lean:126` (inside `RBT.Impl.balRight`)
- **Property**: `DeleteValid`, `DeleteDelete`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-9) 0 (RBT.Tree.E)) (-7) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-6) 0 (RBT.Tree.E))) (-5) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E))) -4)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 11 0 (RBT.Tree.E)) 12 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 16 0 (RBT.Tree.E))) 17 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E))) 11 19)`
- **Invariant violated**: delete must return a valid red-black tree (a red-black tree has the BST order, a black root, no red node with a red child, and the same number of black nodes on every root-to-leaf path) with the bindings of the input minus the deleted key.
- **How the mutation triggers**: In balRight's case of a red left sibling T R a x vx (T B b y vy c), a is passed to balance without being reddened (the original binds a' := redden a), so a keeps one black node too many and the rebuilt left subtree has unequal black heights; reached when a deletion from a right subtree needs this rebalancing case.

### 9. miscolor_delete

- **Variant**: `miscolor_delete`
- **Location**: `EtnaLean/RBT/Impl.lean:225` (inside `RBT.Impl.delete`)
- **Property**: `DeleteValid`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 1 0 (RBT.Tree.E)) 2 0 (RBT.Tree.E)) 0)`
- **Invariant violated**: delete must return a valid red-black tree (a red-black tree has the BST order, a black root, no red node with a red child, and the same number of black nodes on every root-to-leaf path) with the bindings of the input minus the deleted key.
- **How the mutation triggers**: delete returns del x t fuel directly instead of blackening its result, so whenever del returns a tree with a red root, the result violates the black-root invariant.

### 10. miscolor_insert

- **Variant**: `miscolor_insert`
- **Location**: `EtnaLean/RBT/Impl.lean:58` (inside `RBT.Impl.ins`)
- **Property**: `InsertValid`, `InsertDelete`, `DeleteInsert`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) -5 -5 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) -5 -5 0)`
- **Invariant violated**: insert must return a valid red-black tree (a red-black tree has the BST order, a black root, no red node with a red child, and the same number of black nodes on every root-to-leaf path) with the bindings of the input plus the inserted one.
- **How the mutation triggers**: ins creates a new leaf black (T B E x vx E) instead of red. insert only blackens the root, so inserting into a non-empty tree puts one more black node on the path to the new leaf than on the other paths: the black heights differ.

### 11. miscolor_join_1

- **Variant**: `miscolor_join_1`
- **Location**: `EtnaLean/RBT/Impl.lean:145` (inside `RBT.Impl._join`)
- **Property**: `DeleteValid`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-15) 0 (RBT.Tree.E)) (-13) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-6) 0 (RBT.Tree.E)) (-5) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-3) 0 (RBT.Tree.E))))) (-2) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 3 0 (RBT.Tree.E))) 5 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 6 0 (RBT.Tree.E)))) -2)`
- **Invariant violated**: delete must return a valid red-black tree (a red-black tree has the BST order, a black root, no red node with a red child, and the same number of black nodes on every root-to-leaf path) with the bindings of the input minus the deleted key.
- **How the mutation triggers**: In _join of two red trees, when joining the inner subtrees gives a red root T R b' z vz c', the mutant builds T R (T B a x vx b') z vz (T B c' y vy d), painting x and y black instead of red; this adds a black node to every path through the joined tree, so deleting a node whose children reach this join case leaves unequal black heights.

### 12. miscolor_join_2

- **Variant**: `miscolor_join_2`
- **Location**: `EtnaLean/RBT/Impl.lean:157` (inside `RBT.Impl._join`)
- **Property**: `DeleteValid`, `DeleteDelete`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-2) 0 (RBT.Tree.E))) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E))) -1)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 1 0 (RBT.Tree.E))) 15 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 18 0 (RBT.Tree.E))) 19 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 20 0 (RBT.Tree.E))) 15 20)`
- **Invariant violated**: delete must return a valid red-black tree (a red-black tree has the BST order, a black root, no red node with a red child, and the same number of black nodes on every root-to-leaf path) with the bindings of the input minus the deleted key.
- **How the mutation triggers**: In _join of two black trees, when joining the inner subtrees gives a red root T R b' z vz c', the mutant builds T R (T R a x vx b') z vz (T R c' y vy d), painting x and y red instead of black; the result has red nodes with red children and one black node fewer on its paths, so deleting a node whose children reach this join case gives an invalid tree.

### 13. no_balance_insert_1

- **Variant**: `no_balance_insert_1`
- **Location**: `EtnaLean/RBT/Impl.lean:83` (inside `RBT.Impl.ins`)
- **Property**: `InsertValid`, `InsertDelete`, `DeleteInsert`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.E)) -1 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-16) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-7) 0 (RBT.Tree.E))) (-3) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.E))) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) -6 0 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E)) (-2) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-1) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)))) 2 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 18 0 (RBT.Tree.E))) 18 1 0)`
- **Invariant violated**: insert must return a valid red-black tree (a red-black tree has the BST order, a black root, no red node with a red child, and the same number of black nodes on every root-to-leaf path) with the bindings of the input plus the inserted one.
- **How the mutation triggers**: In ins, the x < y branch rebuilds the node as T rb (ins x vx a) y vy b without calling balance, so a red node inserted below a red left child is never rotated away and the tree keeps a red node with a red child.

### 14. no_balance_insert_2

- **Variant**: `no_balance_insert_2`
- **Location**: `EtnaLean/RBT/Impl.lean:89` (inside `RBT.Impl.ins`)
- **Property**: `InsertValid`, `InsertDelete`, `DeleteInsert`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E))) -1 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E)) 4 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 9 0 (RBT.Tree.E)) 12 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 15 0 (RBT.Tree.E)) 19 0 (RBT.Tree.E)))) 17 2 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E)) 0 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 1 0 (RBT.Tree.E)) 2 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 3 0 (RBT.Tree.E)) 9 0 (RBT.Tree.E)))) -4 6 0)`
- **Invariant violated**: insert must return a valid red-black tree (a red-black tree has the BST order, a black root, no red node with a red child, and the same number of black nodes on every root-to-leaf path) with the bindings of the input plus the inserted one.
- **How the mutation triggers**: In ins, the y < x branch rebuilds the node as T rb a y vy (ins x vx b) without calling balance, so a red node inserted below a red right child is never rotated away and the tree keeps a red node with a red child.

### 15. swap_bc

- **Variant**: `swap_bc`
- **Location**: `EtnaLean/RBT/Impl.lean:46` (inside `RBT.Impl.balance`)
- **Property**: `InsertValid`, `DeleteValid`, `InsertPost`, `DeletePost`, `InsertModel`, `DeleteModel`, `InsertInsert`, `InsertDelete`, `DeleteInsert`, `DeleteDelete`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 5 0 (RBT.Tree.E))) 18 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E)))) 4 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.E)) (-19) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-13) 0 (RBT.Tree.E))) (-3) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.E)) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E)))) -13)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E)) (-3) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 6 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 7 0 (RBT.Tree.E)))) 1 1 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-12) 0 (RBT.Tree.E)) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 3 0 (RBT.Tree.E)) 5 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 6 0 (RBT.Tree.E))) 8 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 9 0 (RBT.Tree.E)))) 0 3)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 5 0 (RBT.Tree.E))) 18 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E)))) 4 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.E)) (-19) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-13) 0 (RBT.Tree.E))) (-3) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.E)) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E)))) -13)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E)) (-2) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-1) 0 (RBT.Tree.E)) 1 0 (RBT.Tree.E)) 15 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 20 0 (RBT.Tree.E)))) 1 0 0 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E)) (-3) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 6 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 7 0 (RBT.Tree.E)))) 1 0 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.E)) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E)) 3 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 6 0 (RBT.Tree.E))) 8 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 9 0 (RBT.Tree.E)))) 0 2 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-13) 0 (RBT.Tree.E)) (-12) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-11) 0 (RBT.Tree.E))) (-9) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-7) 0 (RBT.Tree.E)) 0 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 1 0 (RBT.Tree.E))) 2 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 3 0 (RBT.Tree.E)))) 0 -11)`
- **Invariant violated**: balance must keep the BST order of its subtrees (and their bindings) while removing a red-red violation, so that insert and delete return a valid red-black tree with the right bindings.
- **How the mutation triggers**: In balance's case B, a, x, vx, T R (T R b y vy c) z vz d, the mutant builds T B a x vx c and T B b z vz d instead of T B a x vx b and T B c z vz d: b (keys between x and y) and c (keys between y and z) are swapped, so after an insert or delete rebalances through this case the tree is no longer a BST and lookups and later operations go wrong.

### 16. swap_cd

- **Variant**: `swap_cd`
- **Location**: `EtnaLean/RBT/Impl.lean:38` (inside `RBT.Impl.balance`)
- **Property**: `InsertValid`, `DeleteValid`, `InsertPost`, `DeletePost`, `InsertModel`, `DeleteModel`, `InsertInsert`, `InsertDelete`, `DeleteInsert`, `DeleteDelete`
- **Witness(es)**:
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 4 0 (RBT.Tree.E)) 9 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 11 0 (RBT.Tree.E))) 0 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 2 0 (RBT.Tree.E))) 4 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E))) 19)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-2) 0 (RBT.Tree.E))) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E)) 12 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E)))) -4 0 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-4) 0 (RBT.Tree.E)) (-3) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.E))) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 5 0 (RBT.Tree.E)) 8 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 20 0 (RBT.Tree.E)))) 20 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 4 0 (RBT.Tree.E)) 9 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 11 0 (RBT.Tree.E))) 0 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 2 0 (RBT.Tree.E))) 4 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E))) 19)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) 0 0 (RBT.Tree.E)) 1 0 (RBT.Tree.E)) 2 -1 0 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-20) 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.E) (-2) 0 (RBT.Tree.E))) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E)) 12 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 19 0 (RBT.Tree.E)))) -4 0 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-3) 0 (RBT.Tree.E)) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 2 0 (RBT.Tree.E))) 4 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 6 0 (RBT.Tree.E)) 8 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 9 0 (RBT.Tree.E)))) 8 2 0)`
  - `((RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.R) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-9) 0 (RBT.Tree.E)) (-4) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) (-2) 0 (RBT.Tree.E))) (-1) 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 0 0 (RBT.Tree.E))) 1 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 3 0 (RBT.Tree.E)) 13 0 (RBT.Tree.T (RBT.Color.B) (RBT.Tree.E) 14 0 (RBT.Tree.E)))) 0 3)`
- **Invariant violated**: balance must keep the BST order of its subtrees (and their bindings) while removing a red-red violation, so that insert and delete return a valid red-black tree with the right bindings.
- **How the mutation triggers**: In balance's case B, T R (T R a x vx b) y vy c, z, vz, d, the mutant builds T B d z vz c instead of T B c z vz d: c (keys between y and z) and d (keys above z) are swapped around z, so after an insert or delete rebalances through this case the tree is no longer a BST and lookups and later operations go wrong.
