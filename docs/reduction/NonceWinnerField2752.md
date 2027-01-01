# Winner installation after replay-main 7d137fab7 (R.13.4.4)

This supersedes the field update in NonceWinnerInstallation2752.
DirectData now supplies accepted directly and directSource overwrites
the row's signing.accepted from this field. Hence updating only signing
inside d.row would leave the installed accepted set unchanged. For
example, if d.accepted t is constantly false, it would remain false even
when the replacement row accepted a place.

Set winnerData to { d with accepted := fun t =>
(issuedSource (paidOrderedData d (offerInputs input f) hb Q) hb Q t).Wins D }.
The source still uses just the menu, seed, ordinary hash, raw coefficients,
salt and pair. Ordered inputs and the paid catalog ignore this field as well.
Thus winnerSource and winnerAccepted remain definitional equalities. Use
the previous winner proof verbatim. The later statements take their
readouts on the updated data throughout.
