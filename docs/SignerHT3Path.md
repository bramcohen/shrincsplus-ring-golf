# Signer HT3 path to the HT2 call

[SignHT3Path.lean](../src/SignHT3Path.lean) proves
`Alias29.U2752.Signer.Scan.HT3.to_ht2` for the [2,752-byte
signer](SignerImage2752Run.md). It executes the code from `attached`
at `0x1b48` through the call instruction at `0x1c84`. The next PC is
`0x4d18`, with link `0x1c88`. The bound is 5,523 ordinary instructions
and 5,634 cycles including the divisions. This part makes no HASH call.

## Failure-log signer

[SignLogHT3Path2752](../src/SignLogHT3Path2752.lean) reuses this
execution on `SignerLog.image`. The proof of `ht3_code` checks that
the 80 instructions starting at `0x1b48` and the 18 divider instructions
at `0x151c` are unchanged. These are the two code windows required by
`HT3.to_ht2_framed_of_code`. The original entry points specialize
the same proofs to the installed signer.

The signers load the same input and data. If the scan still holds the
initial words at `0xffb360` and `0xffb368`, `ht3_table` supplies the
seven positive moduli. From the decoded `AttachedEntry`, `ht3_run` uses the
pre-scan heap and moduli to reach the HT2 call
with the same bounds and memory guarantees. `ht3_saved` identifies
the packed coordinates at 4320, the copied salt and the four digest
words at entry to HT2.
`ht3_log_word` preserves the failure count and all 26 slots.
Execution inside HT2 remains separate.

[SignLogToHT22752](../src/SignLogToHT22752.lean) starts at `0x13c0`
after a successful history check on a live scan. `Live'.to_ht2`
includes the 310-instruction decoder and the HT3 walk in at most
5,833 ordinary instructions and 6,058 cycles. `ht2_band` preserves the
interval `[0x58000, 0x70000)`, including both bitmaps, the failure count
and all log slots. `HT2Entry` carries the logical log invariant,
the decoded entry and the tree-walk output and memory frame.
`HT2Entry.records` transfers the bitmap invariant and the coordinate
limits from any live scan satisfying `Records`.

`HT2Only'.paidOnly` reduces the paid branch to the heap and modulus
premises and the continuation from a reachable HT2 call. The remaining
compression allowance still excludes exactly the scan query.

[SignLogSavedHT22752](../src/SignLogSavedHT22752.lean) discharges the
heap and modulus premises when the live scan retains the
[saved path data](../src/SignSavedPath.lean). `Live'.saved_to_ht2`
recovers all 822 records and the path tables in the decoder and HT2
states. `paidOnly_of_saved` needs the charge and a continuation at
this reachable call, including the remaining execution inside HT2.

[SignLogHT2Request2752](../src/SignLogHT2Request2752.lean)
also provides the HT2 request used by the lower tree route.
A place selected by the physical history passes both bitmap
checks. The two decoders reach the same state after 310 steps.
The HT3 output frame transfers the request between the original
walk and the failure-log walk without identifying their final
states. The selected height, menu parameters and any supported
retained words are therefore available at the actual call.

`Live'.saved_request` recovers the heap and high words from the
combined saved-path and payload projection. With that projection
on the live scan, `paidOnly_of_requests` leaves the scan charge
and the continuation from HT2 to the caller.

## Entry requirements

* Register x2 is `0x18d0`. Memory at 4352 holds the selected row
  `r < 412`, and `0x1908` holds the initial path cursor `0x710e0`.
* `Children` describes the saved heap starting at `0x50000`, with
  32 bytes per node and the root at index 1. Each internal node
  numbered 2 through 411 has the pointers to children `2i` and
  `2i+1` as the low and high halves of the word at offset 16.
* `Table` requires the seven halfwords starting at `0xffb362` to be
  positive. The image stores 256, 128, 56, 32, 16, 16 and 1 there.
  The slot at `0xffb360` contains zero. The code uses its address
  to select the special top edge and never divides by that slot.

## Effects

[SignHT3Select](../src/SignHT3Select.lean) checks the instruction
words against the image and relates each tested bit and swap to a
heap node and its sibling. The two ranges use different initial masks.

| Rows | Leaf index | First mask | Ordinary edges | Final cursor |
| --- | --- | --- | --- | --- |
| 0–311 | `r + 512` | 256 | 7 | `0x71038` |
| 312–411 | `r + 100` | 128 | 6 | `0x71050` |

[SignHT3Top](../src/SignHT3Top.lean) copies the opposite top quotient
from the saved pair at 5008 or 5024 to field 139. Each remaining
internal edge backs up the cursor by 24 bytes and writes two limbs.
[SignHT3Walk](../src/SignHT3Walk.lean) reads the modulus, overriding
it with one on the last internal edge.
[SignHT3Divide](../src/SignHT3Divide.lean) checks the call to the
128-by-64 divider and both arithmetic branches. The power-of-two
branch divides the full label. The other branch divides the low
120 bits and recombines the quotient with the saved high byte using
the multiplier 131, high product and carry. The result is specified
as the pair of machine words `encoded`.
[SignHT3Strip](../src/SignHT3Strip.lean) proves the loop bound and
the equations for every written pair in reverse traversal order.

[SignHT3Carry](../src/SignHT3Carry.lean) divides the leaf sibling's
128-bit label by 55,304. Field 143 gets the quotient and `0x18f0`
gets the remainder. Field 137 gets the selected leaf's 32-bit nonce.
The signer saves the cursor, clears `0x18f8`, and passes the word
from 4320 shifted right by 28 in x11.

`Output` states the final values relative to the entry memory.
The only possible writes are within `[0x71038, 0x710e0)`, the five
words of fields 137, 139 and 143 described above, and state slots
`0x18f0`, `0x18f8` and `0x1908`. This preserves the saved heap.
`Output.keep` specializes the frame to all retry words and history
bitmap addresses.

The proof leaves establishment of the saved heap and table to the
caller. It gives the machine values computed from the supplied labels
and saved words. Their agreement with the abstract path encoding and
execution of HT2 are separate obligations.

## From a paid scan to the HT2 entry

[SignHistoryToHT2](../src/SignHistoryToHT2.lean) joins the selected
[history path](../src/SignHistoryAttached.lean) to the walk above.
`Scan.Live.to_ht2` starts at the paid branch at `0x13c0` for an
actual selected digest. The caller supplies the heap links and
modulus table at the preceding live scan. Neither the HASH reply
nor the decoder touches a link word. The transfer lemma for the
table uses only the two aligned words in [`0xffb360`, `0xffb370`).

The decoded coordinate supplies the row and its bound. The decoder
also establishes the initial cursor, PC and state register. The
combined execution reaches `0x4d18` in at most 5,833 instructions
and 6,058 cycles with no further HASH. It exposes both the attached
entry and its resulting HT3 output, and preserves the retry words
and bitmap relative to the original live scan.
