# Failed tree report at the caller

## Approach

Use the physical report and the prefix from the start of the stopped
tree run. The latter may include the previous reveal and call, so the
frame up to the request is supplied separately.

## Estimate

Caller dispatch with status zero adds exactly four steps. The physical
prefix must leave those four steps inside the tree cap.

## Proof

Compose the incoming lower frame with the report's full frame. Identify
the caller, stop predicate and failed stage by cases on the layer. Apply
zero dispatch to obtain the endpoint required by the tree comparison.
The status-four internal path is separate because it starts before the
caller and uses the saved link.
