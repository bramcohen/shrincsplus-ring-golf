# Lower columns from the actual decoded entries

For v with DrawRead at wireIndex l and j in the plain-plus-nine index
type, let k = rounds l − v.word j. The packing field at
Plain.first (wireIndex l) + j.val equals the bytes of the saved
three-word record at slot l j.val k in the reveal state.

For HT0 use r.offer.done.selected_draw. Rewrite the owner query with
Front.drawAddress and the actual answer. DrawRead.decoded gives the
same successful decode, so injectivity of some identifies the word
function with decoded. Apply winningField. For HT1 and HT2 take the
preceding lower stage's successful callback. The two states agree on
the pair by callbackPairKept. The input target and position memory
are retained through StageReturn.keep and the callback frame. Use
StageReturn.address to rewrite the query. The same injectivity argument
identifies the successful word with decoded, and Completed.output
reads that word at 0x42000 + 8*j. Thus Reveal.Lower.source is the
claimed mark address. Apply readOne or readTwo respectively.

Move MarkRead along KeptHead.carry. By words_limbs the saved bytes have
value low + (middle + high·2^64)·2^64, equal to the represented node
by the representation equation. The wire value at 129 bits therefore
equals that node. In these three layers every chain's field is below
133 so both LayerFields.marks and PairsEnd.tip use the ordinary mark.
LayerFields.index + 2 is the actual field.

By Draw.readback the word is valid. Geometry gives width = rounds + 1
at every lower index, so the verifier start is k and rounds − k equals
the digit. Apply plainRuns at the castAdd index and foldRuns at the
natAdd index respectively, substituting the mark just identified.
This constructs Columns for all three lower layers on the same Y
that supplies the leaf evaluations.
