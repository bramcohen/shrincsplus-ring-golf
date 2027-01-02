# Transfer across a matching upper block

Keep the place, layer, triple and carry fixed. Let e = (r,b)
be a paidHit matching v. Assume v' agrees with v at every j with
r j = some x. Then e also matches v'. For any other matching hit
at either table, common occupied coordinates have equal values
because both match that table. By paid_common both components
of the chosen witness agree with e.

For a leaf in range define the terminal projection of e to be
Classical.choose applied to paidHit_terminalNode at e and that
index. This is a function of e since proofs of paidHit with the
same arguments are proof irrelevant. Replacing each chosen witness
by e identifies the two terminal projections. No uniqueness of
arbitrary witnesses of PaidTerminalNode is being claimed. Out of
range both projections are none.

For the first query, fix the row tag at both tables. On any present
chosenRecord at v, unfold the option bind to recover its matched
cylinder and apply support_transfer. Rewriting the tag and cylinder
at v' yields the identical chosenRecord. The same tag follows from
agreement on the high set by Step.row.e_hi. Consequently the
deterministic firstAt agrees wherever it returns some q at v.
The answer at q still requires agreement there, supplied by the
occupied-coordinate condition when q is in the successful block.
