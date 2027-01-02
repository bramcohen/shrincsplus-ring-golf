# Chaining the successful paid rows of a fitted receipt

Consider a physical paid launch followed by its ring cut. Take
the fitted source, measured snapshot, seed, coefficient and
schedule witnesses, and the inverse-to-measured endpoint
agreements from the single-row theorem. Assume that the actual
shifted HT3 selector returns a record (b_3), and that the
physical launch word at 0x18f0 equals that record's carry at
the HT3 digit. This is the conclusion of the physical top
cylinder theorem once its input and query agreements have
been proved.

The ring cut supplies successful payment searches for HT2, HT1
and HT0. For HT2 the search entry's predecessor invariant says
the caller is the launch state. Its physical target is therefore
the carry from (b_3). The abstract payment input zero is a
sentinel and is not used as the physical target.

Apply the fitted one-row theorem at HT2. Its matching cylinder
and `Cylinders.select_of_success` show that the actual
`Step.next` returns the extracted opposite record (b_2).
The predecessor, tree address, and incoming carry in
`Step.tag` are the same as the ones passed to the one-row
theorem. Its outgoing equation, evaluated at the actual
HT2 digit, identifies `Payment.result .ht2` with the carry
computed from (b_2).

For HT1 the entry target invariant uses its non-HT2
alternative and equates the caller target with
`Payment.input .ht1`, the preceding payment result. Thus
the physical caller has the carry from (b_2). Apply the
same argument to obtain the actual suffix selector and record
(b_1). The HT0 caller analogously has the carry from (b_1).
Applying the single-row theorem and selector identity gives
the actual `rec0` branch record (b_0).

The three tree numbers in the row tags are the physical
top, suffix and branch indices from the corresponding
`Step` definitions. These are equal by expanding their
definitions. The selected row digits are respectively
(p.2.2.1), (p.2.1), and (p.1).
Apply `clear_ownerCarry_of_rec0` to the final record.
It proves upper clearance and identifies the exact shifted
owner carry with the HT0 payment result, by the output
equation at digit (p.1). This discharges the whole positive
paid cascade given the explicit HT3 record and entry-carry
hypotheses. The focused owner first exit is still required
to put the place in the census keep set.
