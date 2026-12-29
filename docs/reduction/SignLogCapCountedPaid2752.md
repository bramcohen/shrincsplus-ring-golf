# Counted search in the paid interface

The counted path already gives a search result, the table at
the endpoint, and the required execution bound. Project these
three from the same witness. The extra frame proof is dispensable
when the consumer asks for `CountedRun`.

The HT2 launch reaches a request with a table. Its postcondition
is definitionally `Enter .ht2`. Similarly the HT1 and HT0 entries
agree with the counted entries. At ring entry keep `Leave .ht0`
as the owner's input to retain the table. Thus `CountedPaths.paid`
provides `PaidRows` and `counted_components` gives `Components`
with the top return as an additional premise.

No new instructions are charged. Recheck the three row budgets with
`scripts/SignLogCapCountedPaid2752.py`. The owner, search invariant,
HT2 launch and top return remain hypotheses.
