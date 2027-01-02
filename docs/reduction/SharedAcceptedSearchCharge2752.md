# Charge the successful search at its last physical offer

A seek ending at an actual root offer charges the increase in weighted
records and one callback. A terminal miss can also charge one refused
join. On a successful lower report the endpoint of the search is its
last screened offer, so that extra charge is absent. To make this
argument on the receipts, store the screened-decline fact on each
physical `NativeOfferTape.more` constructor. It follows from the same
callback action and `Again` witness as the recursive physical run,
using the carry word of the root hit itself.

The decline fact belongs to the tape because the tape separately
encodes how the search continued. A list of offers alone does not
identify that continuation. For example, the same singleton list can
be indexed by a terminal offer receipt and by an offer followed by a
miss with no additional offers. An accepted last offer rules out the
second case once every resumed receipt carries its decline.

Let `a` be the final offer of a receipt list and suppose its screened
test at its own carry is true. Induct over the receipt tape. An empty
miss lacks `a`. On a terminal offer the list identifies `a` and the
one-round charge identity applies. If a resumed offer has an empty
remaining list, it would be `a`, contradicting the recorded decline.
If its remaining list is nonempty, that list also ends at `a`. Add its
inductive charge identity to the current one-round identity and
cancel the intermediate weighted record count. Thus the exact search
bill is the increase in weighted records up to `a.heap`, plus the
number of offers.

For the matched report, `NativeOfferStatuses.accepted_prefix` yields
its last accepted offer at the carry saved by the stage entry. The
per-offer frame shows this equals the carry at the last hit. On the
initial empty heap the record increase is just the final weighted
count. Consequently a budget proof for that last offer heap and the
priced offer clock supply the ordinary search charge on the same
physical tape, with zero refused-join surcharge.
