# Preserve the saved tree through a continuing retry

## Approach

Use the retry join at the invariant that additionally records
the chosen tree and its path tables. Require the saved path data
at the join and the same retry data as for the base live state.

## Estimate

The same 32 instructions suffice. No additional machine work
is required to retain the saved path.

## Proof

The restore writes below both saved ranges. The stable projection
therefore transfers the saved tree data to the new memory view.
The slot and salt tests, append log and history arguments are
the same as for the ordinary retry join.
