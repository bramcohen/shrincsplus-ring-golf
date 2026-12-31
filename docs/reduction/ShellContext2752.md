# Sharing contexts across the reduction shell

Work in the complete RoleComparison module graph. Include table-labelled
modules if their underlying role is reduction. Keep the original module
names as entry points. Make no inference from an absent user.

## Construction and invariant

Direct each edge from prerequisite to user. Start with all indegrees.
At an outer step emit a ready module. If it belongs to a selected
family, allow further ready modules of that same family with identical
initial context, up to a size and count limit. Recompute readiness
after every member. Stop the block before taking any module with a
different context. Give the first member all original imports outside
the block, deduplicated. Forward every other member by one import of
the first. No other import changes.

After each block, every old edge with both endpoints emitted is
realized by an earlier declaration in the block or by transitive
import. Indeed the earliest block containing the user cannot precede
the prerequisite block by readiness. In a common block, readiness also
gives declaration order. For distinct blocks, the first member imports
the prerequisite by its original name and the user either is this
first member or imports it. The new graph is acyclic by block order,
with first member before forwarders. Downstream users may now see
extra declarations. Restricting roots later can change the cost.

Factor only identical leading commands through the matched closing
scopes. Keep a fresh anonymous section around each residual body so
local options, instances, attributes, variables and opens end at the
old boundary. Preserve checks inside that section. This is source
scheduling, with **no** new Lean proposition. The required Lean
statements are exactly the original declarations with their original
binders, hypotheses and results. No change to μG.

File-private names, imported instances, name resolution, syntax
extensions, generated names and module conflicts can invalidate an
otherwise well-ordered block. Graph order alone cannot certify Lean
elaboration. Split failing blocks and time the entire closure before
booking any saving. The experiment must charge every forwarding file
and avoid adding earlier header, whitespace, pruning or import credits.
