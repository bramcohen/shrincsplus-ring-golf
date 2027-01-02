# The physical lower offer request

The live lower offer callback has an exact prefix in `priced_enter`. Its
stopped interpreter runs for 40 instructions to the `Answered` state `u`
and its request list is the singleton `[query (parent l) s]`.

For any continuation fuel `f`, apply `Nonce.stoppedQueries` with stopped fuel
40 and raw fuel `40 + f`. The `Prefix` proof at continuation fuel zero makes
the evaluated stopped state `u` and the stopped step count 40. The
`TracePrefix` proof at zero supplies the singleton list. The raw trace
therefore consists of this singleton followed by the calls from `u` at fuel
`f`. This argument applies to any stopped prefix that supplies both `Prefix`
and `TracePrefix`, with 40 replaced by its certified step count.

The only request of the offer entry is outside the message region. Its first
word is a memory word shifted left by 12, OR-ed with `4 + 256 * parent.idx`.
The low bit is zero for all three parents. A request in the message region
has first word 3, whose low bit is one. Equivalently, each of the three
64-bit first-word formulas differs from 3 for every memory word, which is a
bit-vector decision statement independent of the hash and machine state.

The fixed-hash `priced_enter` result still supplies the block bound and the
answer state used by `oriented_price`. Its untraced ordinary return can be
appended using the raw prefix equation of `Steps`, without adding a query.
The same two cases of a short or exhausted offer path are already ordinary
`Steps` in `oriented_price`. The remaining lower-stage query obligations are
the preceding search path and the restart links between offers.
