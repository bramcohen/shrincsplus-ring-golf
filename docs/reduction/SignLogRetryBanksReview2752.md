# Review of the physical mark bank handoffs

I checked RetryBanks at c3d6c23098 against traversal 3015b148f and
A5 at 9aea5f080, then A5Install at 4ec1c4af94 and A5Carry at
f6943811f5. I also compared the latter statements with the combined
A5 changes at 8822b3e1c. These are paper verdicts. The producer and
frame strengthenings in RetryBanks remain proof obligations.

## SignLogRetryBanks2752 — verified as an induction design

The persistent invariant TopBank belongs to the current scan state.
The three lower banks are produced afresh. On a selected report use
the incoming bank to bound the reveal sources, and carry the new bank
through to the next consumer. On a failed paid visit only TopBank
must reach the next scan. Applying the same preservation requirement
to the current lower buffer across its own build would be too strong.

**HT3.** I checked the proposed inverse at every k from 0 through
389339. With (f,r)=divmod(k,945), take (j,d)=(0,r) below 42 and
(1+floor((r−42)/43),(r−42)%43) otherwise. This gives
945f+max(43j−1,0)+d=k with the last entry (411,21,42).
Top.leaves_shape supplies both the getD membership bounds and Small.
Built.outputs and stored_iff recover the full record. The third
word is zero extended from the chosen half of the high doubleword,
so either parity gives the original bit 128. Concatenating it with
the lower 128 bits recovers the node because 131·2^121 < 2^129.

For Retained.Trace.unique use the same legacy entry at 0x5808
and the same h and link. The count is

    4 + 31165283 + 9 = 31165296.

The middle segment alone starts at 0x5e04 and ends at 0x5818.
TopCall.Code.ports supplies the last nine instructions through
0x583c. LeafRetainedTree.signer exhibits exactly the split. In
SignLogHT3Within2752 expose these nine at the front of the
FirstEntry continuation before changing image. Compare legacy
endpoints first and transport the same endpoint by the installed
code proof. Comparing two runs from different PCs, or using the
bank conclusion at the later first-seek PC without a frame, fails.

The remaining HT3 frame extension needs the actual store bounds.
CallerAddr excludes the split bank. LazyJoin.bank_keep as currently
stated covers the specific 128/64 join. For other frames use the
actual address bound on the complete record, tag or output write,
as proposed. The exclusive ends of the low and high arrays are
0xe20dc0 and 0xfbc370. At boot keep these through the post-return
code and the first scan. TopBounds at the returned tree controls
different fields.

**Lower producers.** The table uses exclusive ends of live words.

| Producer | Chosen word | Records | Begin | End |
| --- | --- | ---: | --- | --- |
| HT2 | 0x10f8 | 1134 | 0x820000 | 0x826a50 |
| HT1 | 0x10f0 | 946 | 0x810000 | 0x8158b0 |
| HT0 | 0x10e8 | 1134 | 0x800000 | 0x806a50 |

The reservation 24·1134 fits within each stride. GroupFrame.frame
thus transports other buffers, whereas All.Fixed only suffices
for the top bank among these four. At selected b, Built.visit at
b/12,b%12 gives the actual leaf and conditional suffix Buffer.
Its entering choice equals the builder's saved b. Subtracting
12·(b/12)+b%12 gives zero. At chain j use the preserved coefficient
words and x27, with x9=j, hence 22·(b%12)+j+1 ≤ 264.
The existing polyAt_lt and horner_exact suffice at the initial
mark. Retain the result equation in turn_run to bound each next
mark, then use the final Saved separately. An induction over hash
turns alone misses the terminal mark. The weaker fact that the
last word is at most one permits 2^129−1, above the desired bound.

**Storage and retries.** Summing list_step from zero with cap_sum
gives the following exclusive ends. The zero capacities at indices
0 and 1 justify starting the finite sum at 2.

| Layer | Total | 0xc0000 + 72·total |
| --- | ---: | --- |
| HT0 | 98224 | 0x77e980 |
| HT1 | 101520 | 0x7b8880 |
| HT2 | 101064 | 0x7b0840 |

All are strictly below 0x800000. At the two head tables the spare
40C after the first run exceeds 512 for either child. Ready.mem
applies from 0x800000 upward and high_away covers callback returns.
The exceptional status-four branch still requires its own memory
projection. For the owner caps the weighted sums 54916,56420,63620
give ends 0x4c9520,0x4e3c20,0x562520. Preserve the output array
end as well as its starting pointer. SearchFrame in this argument
is the proposed structure in SignLogHeapCaller2752.md.

The failure clause of ComparedVisit quantifies over the actual
runPrefix for each failed stage. Pairing its counts with TopBank
there supplies exactly the extra premise at failure_exact.
history_band lies below 0x70000, and reenter_mem applies above
4160. The same reenter endpoint therefore has ScanB at i+1,j+1
when active. An ordinary skip increments only i. No extra execution
or cost allowance follows from strengthening these predicates.

## SignLogA5Install2752 — verified

Bounds.high alone permits limitAt=0x800000. For instance the
individual numeric constraints allow beginAt=0x7fffe0, n=0 and
capacity one for an internal frame. The first clear could then
overwrite the first HT0 alternative. Beyond does not cover this.

Unfold Nodes twice at the row endpoint. The first cap is zero
and the next is 12250. Zero-extending Face.limit for j=0,1 gives
the following precise ranges, with no wrap at 32 bits.

| Frame | Head pointer | Last 8-byte store | Exclusive end |
| --- | --- | --- | --- |
| 2 | 0x163b40 | 0x163d38 | 0x163d40 |
| 3 | 0x23b090 | 0x23b288 | 0x23b290 |

Thus Cleared.other suffices for every high address. Compose with
the allocation frame and the four prologue memory exceptions.
At 8822b3e1c installedHead and installedSlot give these bounds
and install supplies Ready.high on the same witness. This is
stronger than the separate installHigh existential in the note
and avoids a second execution comparison. The selector's only
exception 0x18f8 and the menu clear region below 0x100000 do
not intersect the banks.

## SignLogA5Carry2752 — verified

FlatBank is LowerBank after unfolding slot and markAddr. Reversal
uses width−1−digit for actual reads. Opening.choices instead ranges
directly over all 21·54 HT0 slots. Its quantifier survives changing
x17 to the selected tip. Keep this entire bank until the physical
opening, including the initial 512 bytes above.

The updated launchOfBounds uses attached_kept followed by output_kept
from old through decode and walk. The strengthened launchGoal now
takes TopBank x.old explicitly. Retain a separate old statement if
a caller still expects the former type. The selected handedStep
carries both bounds at z. For treeRun use Output.frame at the earlier
path endpoint, and for the next Entry use Handoff.frame at z. The
bound k≤32 and dst k=0x710e0−24k put all bank addresses in the
protected range. On a miss stopped_zero suffices. ProductAt keeps
TopBank on both arms and nextBank on selection. In the later Front
both bankAtSeek and choicesAtSeek refer to the physical side. These
transport arguments are conditional on the actual producer bounds.
