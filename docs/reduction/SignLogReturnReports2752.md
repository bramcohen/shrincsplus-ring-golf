# Producing lower reports from tree return states

## Approach

Compare the physical and normalized executions at the return PC.
The normalized executions use the base and selected places separately.
Supply their actual prefix query lists to the return. This avoids
assuming either a final target equality or any equality between runs
stopped at the reveal.

## Estimate

After a successful return, the first reveal is at most
684 × depth + 682 steps away. There are at most nine child links.
Only the two root pointers, the child-link words on the selected path,
and two label limbs for the lowest sibling need agree. The dispatch
on zero takes four steps to the miss. Neither successful suffix adds
queries. The normalized and physical prefixes may use different fuel.

## Proof

Apply the stopped dispatch and descent to each successful normalized
return. Finishing its prefix at the reveal proves the corresponding
result and accounts for the trace, so query inclusion at return
transfers to the full normalized calls. The physical report supplies
the selected trail and the saved scan words. Match its pointers and
limbs against the selected normalized return to identify the target
using the descent lemma. Two paths to the first reveal have identical
endpoints by evaluation at a common fuel. In the zero case the base
run stops at the miss PC, distinct from the reveal PC. The remaining
execution obligation is to produce the return states and these local
relations from the tree loop, including the step caps.
