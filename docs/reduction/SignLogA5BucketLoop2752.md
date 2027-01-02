# The whole paid root bucket loop

At the scan call keep a paired inventory, the same chain list and
terminal, physical occupancy of every listed record and the supplier,
both ScanCallers, positive physical count, common x20 and x26, and
on each side RowData with x13 = STEP and x14 = side(STEP). Require
equal STEP. The supplier frame is one of the two child frames and
so is at least 0x101080, strictly above the cursor dword 0x101058.
Alignment alone would not exclude aliasing with that dword.

Use actual paired scans and callbacks to define reachability from
this call. A continuing edge records the scan on p::ps, both Done
and Resume witnesses at the two atOffer states and the nineteen
instruction reloads to the successor scans. Keep the original
invariant at the initial call. The following argument derives it
at every successor, without a hypothesis that another well-formed
chain appears.

1. At the offer the root, pass and twins have their common values.
   If Done and Resume both hold, the PC is the seek word because
   pass is zero. Every Done.exit except resume has the link PC,
   different from seek at all three heights. Therefore the debited
   count is nonzero. Done.snapshot gives the old x26.
2. Apply restart on each side using the common p+28 cursor. Obtain
   all Entry proofs from the physical inventory. The saved STEP is
   unchanged and the supplier address equals the previous x20.
   The lower bound on the supplier frame is preserved by the same
   draw equality. The new x13 and x14 are recomputed by reload.
3. Move the paired inventory from the scan returns to the two new
   scans by keepInventory, using callbackHeap and the unchanged
   memory of atOffer and reload. Move occupancy from the old scan
   to the new one by cursorLive and keepOccupied. The two chains
   are the actual remaining suffix by Restart.next.

For fixed B ≥ 84845 give each side at a scan

    B + 18 + 40·slots(s) + its own credit.

Here slots(s) is the physical count. Induct on the remaining list.
On empty, spend at most 14 for the scan and four to advance.
Continue with B + 40·slots(s) and the respective credits at the
new seeks. On p::ps, spend 14 and five to arrive at the offer with

    L = B + 39 + 40·(slots(s)−1)

plus each credit. Positivity makes L+19 exactly the scan budget
before credit. Use Front.offerPair. Its selection premise concerns
only actual selected endpoints of this reachable scan. The strict
decrease on resume gives slots(i) ≤ slots(s)−1 after callback and
reload, since all other instructions keep counts. The next scan
requires B + 18 + 40·slots(i), plus nineteen for the reload.
This is at most L, with two steps spare. The callback itself is
charged to credit. Apply induction on ps and prepend the reload.
All continuations here use the actual endpoint witnesses.

This leaves the two semantic continuations. Selection must supply
OfferReads for both paths. Empty must continue from the advanced
seeks with the remaining traversal resources. The 18-step empty
allowance belongs to the fixed work per supplier, and is not
charged again at each resume.
