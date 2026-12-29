# From reached capped orders to the active row interface

## Approach

Use the actual finite table in the active row. Every packet contains
eight words, so a synthetic state with a 64-byte input realizes it.
Consequently coverage of machine hash inputs already gives a header
for each selected region. No independent table extension is needed.

## Estimate

At an active state the payment count is below 15. The remaining salt
counter is positive and is one plus remFuel. The earlier replay uses
the same history, outside paint, and updated tape position.

## Proof

Instantiate the reached-order conversion with the selected place and
stage. The changed answers range over the entire installed region.
The source of replay is logReplay on this table. Use the earlier
region disjointness and seed lemmas to supply the remaining fields
of CapRowInput. The unresolved premise is the supplied reached-order
law for active eligible stages under each outside paint.

## Lean

SignLogCapActive2752 defines CapSearch and cap_input. The script
checks counter endpoints and the eight-word query layout.
