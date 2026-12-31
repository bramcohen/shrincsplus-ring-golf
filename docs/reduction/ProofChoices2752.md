# Proof choices for the 2,752-byte submission

**Gap 24,600,952 B. Conditional room 427.287989893 candidate μG**
at direct low and tight 624 pricing. The separate allowances before
scaling are **296 low and 3.318490382 heavy μG**. Prices below use
these units. After the speed package only 221.85 low and 0.090299006
heavy remain. The final security target is unchanged.

| Family | Bytes now | Trade | Bytes saved | μG spent | Work |
|---|---:|---|---:|---:|---|
| LargeFirst | 908,358 | Drop endpoint 20 and use one bound across (13,33] in both rows. | 268,230 | 3/1048576 heavy | New comparison proof |
| LargeFirst | 908,358 | Drop endpoint 13 instead and use the adjacent bracket. | 265,119 | 0.0349884033203125 heavy | New comparison proof |
| LargeFirst | 908,358 | Remove the first and middle split and pay the spill separately. | 0 | 1547711/1048576 heavy | New sum proof |
| InteriorBand | 571,148 | Use binary exclusion and raise the joint ceiling from 2135.5 to 2182.5. | 15,000 | 47 low | New exclusion proof |
| InteriorBand | 571,148 | Remove 27 cases and raise the joint ceiling by their tick allowance. | −4,096 | 0.961780548095703125 low | New case bounds |
| ChainRadius | 801,584 | Pool the two Walk estimates and charge the larger retained sum inside the existing cap. | −120,000 | 0.924123373 within F | New comparison proof |

**For size**, dropping 20 and using binary together target 283,230 B.
Both are already in the speed plan. Choose at most one row per family.
Current bytes are allocated hand source. Savings are gross route estimates
including tables, before overlap checks. [Arithmetic and evidence](RouteMenu2752.md).

**Exact identities or no priced relaxation** — SignLog, FinalP, OrdinaryHistory, ChainRepair, Top2752, HighSource and TransportBottom together account for 10,918,369 B.
