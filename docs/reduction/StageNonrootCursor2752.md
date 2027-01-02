# CERT.3.2.6.C — lexicographic cursor progress at nonroot frames

Order a nonroot frame's search position by its STEP
and then the unsigned value of its saved cursor
word. A seek may change the active frame and a
resume may pop to its parent. Neither operation
changes the positions of the untouched frames.
An insertion may change records or flags but
preserves STEP and CUR. The terminal branch keeps
the positions as well.

For the active nonroot row, exhaustion increases
STEP by one. Clearing CUR at that point is therefore
a strict increase in the stated order. A hit leaves
STEP unchanged and writes the slot with partner
rank c+i+1, where the row began at rank c and the
first hit was i slots later. If this is a resumed
row after a child insertion the cursor was zero,
and the new positive byte address is greater. If
it resumed an existing row, the old cursor was the
slot at c. Both slots are in the same partner frame,
and rec_toNat and the installed list range identify
their unwrapped addresses as START+32c and
START+32(c+i+1). That is a strict cursor increase.

For a realized live row, Shape.cursor supplies the
old cursor slot and curIdx_eq identifies its index.
Its partner range fits by Shape.partner and the
realized capacity. For a pop from a child,
Shape.resume_facts supplies the zero parent cursor
and resume_row_frame gives the partner bounds of the
popped row. A root row or root pop edits only frame
one, which is outside this result. Thus every phase
preserves or increases the nonroot positions, with
strict increase at each row hit.

This order extends along a finite realized orbit
by transitivity and head_step. To exclude a repeated
matched rank pair from an orbit starting in seek,
use the preceding row hit of each match. An equal
rank pair in the same frame would recover the same
STEP by row_hit_half_step and the same saved
partner cursor. But the second row hit strictly
increases that position over its predecessor, whose
position is already at least the first hit's
position. The contradiction is independent of
the tag values. The root needs its own increasing
bucket-link argument across callbacks; this paper
does not use byte-address order for the root's
head selection and link traversal.
