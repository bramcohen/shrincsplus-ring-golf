# A zero-block suffix after owner selection

There is room to charge **154 additional blocks per paid attempt**
within the unchanged 20324 starting allowance if the successful
owner cut uses SelectedReturn. This applies to paid failures too.
It is a margin in the signing moment. It does not increase the
termination budget or justify additional calls on a skip.

## Last physical cut

All source citations in this section are at df3dfa691. Put the end
of the owner success charge at the state with SelectedReturn in
SignLogOwnerRow2752, after paying the final callback. The callback
itself costs one block by SignLogCapWalkOffer2752.offer. Its body
and return are included in that theorem. In the selected case the
premise of SignLogCapWalkPay2752.paid_edge supplies SelectedReturn
from the successful callback, absence of veto and the children.
Deriving this premise at every such reached state still needs the
walk invariant and opening data.

Unpack SelectedReturn to get OwnerCodec.Returned, k + height l = 36
and Reveal.Opening.Ready at the tip. Apply
SignLogOwnerCycles2752.selected_segment with the same log_layout
and tail_code used in SignLogCapOwnerClose2752.close. Specialize
the postcondition to False. SignLogCapGuard2752.reject at
installed.exit and the same hash h supplies the exit at PC 0x136c
since Done in SignLogCapTermination2752 is definitionally False.
No new choice of a successful packing is required. In pack_segment
the refusing branch uses status_fail and the rejecting exit. The
other branch uses status_pass. Both have zero block allowance.

This gives FixedSegment image h (fun _ => False) t 0 84945.
By VerificationFixedHash.FixedSegment.sound at the actual remaining
fuel the number of compressions from t is at most zero. In particular
the segment cannot request a new hash before rejection or the final
halt. The alternative at the owner boundary with retry status 0 or 4
also admits no additional blocks up to the next cut by
SignLogCapOwnerClose2752.close. Use the old retry continuation in
that case because control can reach a later scan.

The zero terminal price in blocks is therefore valid for the charged
execution. It does not follow from just the scalar bound on the total
owner walk. The selected callback and every operation through
SelectedReturn must already be covered by the owner indicator charge.
All other charges, including the 97 owner allowance, stay unchanged.

## Rate calculation

The original recurrence in SignerPriceCheck2752.md used a successful
suffix of 154 blocks. Keep that check as a reference. In the new
calculation start the four-level recurrence at Y₋₁ = 1. For any
integer e ≥ 0 multiply the **entire paid summand** by u^e, where u
is the rational rate overestimate in that script. This prices e extra
blocks on each paid visit, once per attempt and irrespective of its
outcome or stratum. In Sheet terms multiply gain 2, loss 2 and shared
by that factor. The first three inner accounts, setup, width average
and skip multiplier are unchanged. Recompute all fifteen levels,
including the revised v in every failure term.

Run python3 -IB docs/reduction/scripts/SignerPriceCheck2752.py.
The following figures are rounded upward at each level and at the
final multiplication.

| Successful suffix | Extra per paid visit | V₀ | Moment bound |
|---:|---:|---:|---:|
| 154 | 0 | 20323.937922 | 65517.501596 |
| 0 | 0 | 20314.671253 | 65487.628990 |
| 0 | 154 | 20323.951537 | 65517.545486 |
| 0 | 155 | 20324.011813 | 65517.739796 |
| 0 | 248 | 20329.618213 | 65535.812933 |
| 0 | 249 | 20329.678505 | 65536.007294 |

The quoted prices are nondecreasing in e by induction from level 15.
For this check the cutoff for the existing Sheet.start field is 154.
Using 248 would require revising the start field and its final room
calculation. An upper estimate over a threshold says only that this
particular bound fails to certify the threshold. The physical price
estimates and the setup comparison remain conditional as in the
other signer notes.
