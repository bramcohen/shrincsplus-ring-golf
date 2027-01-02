# The measured frame decoder and signing row use the same top pair

Consider the same frozen snapshot in two ways. Its
`posteriorOrdinary` is the retained ordinary-word completion.
Its physical reference reinstalls its raw coefficients at
`seed128 0`. The frame decoder uses the clean normalized scan
of the former. The actual signing row uses the normalized top
pair on the latter.

Coefficient reinstallation preserves the normalized top pair.
The top leaf program is evaluated under `TopReplay.mixed`.
That mixed hash reads the ordinary hash only at classified chain
addresses. Every installed coefficient request has no chain
class by `cls_prfL`, so the two mixed hashes agree on all
classified inputs; they already use the same raw reference at
the other inputs. The subsequent top scan reads tree packets.
Their low byte is zero or four by the actual tree classification
lemma. An installed coefficient request has low byte one, so
installation does not change the answer at a top-scan query.
Apply `extra_scan_fixed` to the unchanged leaf program and the
unchanged scan reads. This proves equality of the normalized
pair before and after coefficient installation, including the
absent case.

Use `SignedRow.clean_normalized` to remove the cleaning of the
ordinary hash in `carryOfTop`. The physical reference of the
snapshot is precisely the zero extension of the coefficient
installation into `posteriorOrdinary`. Its normalized pair is
therefore the same pair used by the frame decoder, with the
same default pair in both definitions. The carry obtained from
this pair marks exactly the source row's signing pair. This
does not establish that the service's accepted set is the
screening predicate of the frame decoder; it proves the
shared top-pair input of that comparison.
