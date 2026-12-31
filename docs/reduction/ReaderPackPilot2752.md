# Pack41 development pilot

Use the unminified low16 revision d80a687bb50a6b6507976c5ebc97a7ac68ca757b
with the forty-one int3m and int3n roots. Use the same supplemental
source directories as the build queue. Generate flat helper modules so
the queue can address each helper directly. This experiment retains
normal kernel checking.

Reproduce Pack41 grouping by dependency order, global effects,
external import profile and declaration conflicts. Keep parser providers
isolated. The ordinary limit is 64 members and 5000000 source bytes.
Use stable sorted inputs to topological order. Preserve the first
occurrence of each cross-group import. Each earlier member is wrapped
in an anonymous section with its remaining namespaces and sections
closed inside it. The last member has the ordinary file boundary.
Leave bodies including local notation, options, proofs and axiom
reports unchanged. Keep a map from each helper to its ordered members.

Pilot entry 519 has 50 entries in its dependency closure, covering 596
original modules. A successful queue result can test merging on this
subset only. Private names, syntax and interactions between declarations
from sibling modules still need validation on the full graph. In
particular, a helper containing unrelated heavyweight checks can exceed
the memory allowance even when each check passed separately.
