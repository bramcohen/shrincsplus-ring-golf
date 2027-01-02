# Classify the historical queries at every live canonical cut

For a sample, read the raw query list up to its actual canonical cut.
The claim is that every entry is a message query, a common query, or
has `RecordedPermission` under the canonical `fsAt`. Here
`RecordedPermission` includes the restriction that the row was at or
above the recorded failure. The claim runs alongside `canonical_cut_bank`.

At cut zero, the native boot-to-first-scan trace has exactly the query
list of `startup`. Its completeness comes from `startup_first_with_path`
and the zero-fuel specialization of the stopped tape's splitting law.
The first cut is at the same length by the existing canonical base
proof. Apply the boot witness's common-query guarantee. It is equivalent
to the startup query guarantee by the query equality in the same
`startup_first_with_path` witness.

For the induction step use the same physical endpoint as the bank
proof. The `SignFloor.ordered_split` law at the originating open cut
splits the entire raw list into the older global prefix and the exact
local suffix. It preserves order and repeated requests.

- In the skip case the native tail is ordinary. The twelve-step scan
  preparation followed by the actual HASH and that tail contribute
  exactly the singleton index query. The existing skip proof identifies
  its endpoint with the following canonical cut. Its physical scan
  witness uses the old history, so its `Both` gives a common-memory
  transfer from the old history to the new canonical `fsAt`.
- In the paid case split the raw suffix again immediately after the
  original HASH. The first thirteen steps contribute exactly the
  singleton index query. The timed continuation to the physical kept
  successor contributes its exact paid list, by its zero-fuel
  specialization. The active outcome's row bounds say that every
  paid request is permitted at an ancestor of the actual failure.
  Consequently it has `RecordedPermission` under the newly prepended
  failure record. Historical permissions from the old cut continue to
  hold after prepending the record. As in the skip case, the final
  physical scan witness and the canonical following scan witness have
  the same memory, so use `recorded_permission_common_memory` to
  transfer to `fsAt`. The bank proof already excludes both terminal
  alternatives when the following canonical cut is live.

The scan's singleton query has the message tag by `message_tag`.
There is no need to infer raw query membership from the block count,
or to equate the chosen history lists. The quantified induction uses
persistence of the stopped live status to obtain a live predecessor.

This proves historical classification up to the originating cut.
Classifying the observation at an interior reached stage additionally
requires the exact higher-row prefix of the same paid attempt.
