# Two more execution proofs shared by placement

W21.59 extends the approach of NonceBootSites2752 at fd3612465
to the narrow loop and the owner screen. Exclude the token, count
and selected-tree copy proofs already treated there and in
NonceBootCopy2752. In both cases vary the image only through
the explicit CodeAt and Steps arguments. Retain the concrete
placement proofs for each image and the old public wrappers.

## Narrow

In SignNarrow2752 use the following proposed statement.

~~~lean
theorem runAt {im : Image}
    (setup_at : CodeAt im 4372 setupCode)
    (body_at : CodeAt im 4400 bodyCode)
    {s : MachineState} (pc : s.pc = 4372) :
    ∃ t, Steps im s 3589 3589 t ∧ Done s t
~~~

Keep setup_run, body_run and partial_run parametrized by the same
im. The setup yields Cursor at zero and the frame for Partial.
Each body application at n < 398 advances Cursor to n+1 and
extends the Partial frame by transitivity. Induct up to n = 398
with costs 7 + 9*n, giving 3589 at exit. The concluding projection
to Done is image independent. Supply the original setup and body
proofs at Signer.image and the two checks from SignLogCapNarrow2752
at SignerLog.image. Local private code constants have the same
literal definitions at both sites.

## Screen

In SignHT0Screen, after the necessary code definitions, propose

~~~lean
theorem runAt {im : Image}
    (setup_at : CodeAt im 0x229c setupCode)
    (count_at : CodeAt im 0x22b0 countCode)
    (check_at : CodeAt im 0x22c8 checkCode)
    (reset_at : CodeAt im 0x22d0 resetCode)
    (mask_at : CodeAt im 0x261c maskCode)
    (refuse_at : CodeAt im 0x262c refuseCode)
    (stop_at : CodeAt im 0x2640 (endCode 4))
    (no_at : CodeAt im 0x2214 (endCode 0))
    (yes_at : CodeAt im 0x2624 (endCode 1))
    (pairs : ∀ {s : MachineState}, s.pc = 0x22d4 →
      s.getReg .x13 = 0x420a8 → s.getReg .x14 = 0 →
      ∃ t, Steps im s (price (digits s) 0 rows) (price (digits s) 0 rows) t ∧
        t.pc = 0x261c ∧ Keeps s t ∧ t.getReg .x14 = mask (digits s) 0 0 rows)
    {entry : MachineState} (atPC : entry.pc = 0x229c)
    (base : entry.getReg .x2 = 0x18d0)
    (even : (entry.getReg .x31).toNat % 2 = 0) :
    ∃ t, Steps im entry (cost (digits entry)) (cost (digits entry)) t ∧ Done entry t
~~~

Keep each helper's subset of these arguments, including im in
the fetch in finish. The setup and 21 count iterations give
5 + 6*21 steps. The check brings starts to 133. On the early
failure reuse its restored state. Otherwise reset, invoke pairs
at the same ptr with zero accumulator and then run the mask test.
The branch on passed gives the same two PCs and screeningCost.
The even return link follows from the restored link and even.
Apply finish on success. On failure keep the refused branch and
its two possible exits. Use the existing cost expression case by
case. No image equivalence is needed. The pairs proofs really
differ. SignHT0Rows uses table_run and SignLogOwnerScreen2752
uses table_run_in with extra zero and its own rows_at. Supply
these proofs separately at the two calls.

## Census

Run `python3 -I -B docs/reduction/scripts/ReaderImageSteps2752.py OVERLAY BLOBS BYPASS`
with the same signer inputs as ReaderDefaultProof2752. The script
compares the corresponding declarations after whitespace and
qualification normalization, with a separate pairs statement
comparison. It cannot certify Lean name resolution. Count only
the later helper bodies and local structures, excluding placement
and code literals. After W21.57 substitutions and removing all
whitespace the two cuts offer 2811 and 5363 B. Clipping each
identifier or dotted sequence to three characters leaves 1702
and 3223 B. Reserve 3425 B in total for new parameters, wrapper
calls, reports and other overlap. Target 1500 B beyond earlier
cuts, zero μG and no CPU saving booked. Skip if either legacy
execution drops out or if integration consumes the reserve.
No Lean run was made.
