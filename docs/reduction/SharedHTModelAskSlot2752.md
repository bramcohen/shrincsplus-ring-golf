# Recover the packet from a bottom-up model slot

The slot layout identifies a frame, a kind and an ordinal for each
word. Connecting that ordinal to an issued native read also
requires the packet equation for the model slot.

For a single tip, the output slot at ordinal (k) always asks
the first-tip packet at (k). For a double tip, the scratch slot
at (k) asks the first packet. The output slot at (k) asks
the second packet with the scratch word at that same ordinal.
These are the two cases of `doubleTip.ask`; their numeric
indices are (k) and (mathrm{cap}+k).

At a join let (L_T) and (R_T) be the two child slot counts.
The left child slot (k) is at index (k), and the right one
is at (L_T+k). The join's schedule restricts the ambient
words to the corresponding child embedding and invokes that
child's schedule. At its own output slot (k), the join has
index (L_T+R_T+k). Both child-index tests are false. If the
child evaluations succeed with lists (L,R), the schedule
reads element (k) of the alternating discovery list truncated
to the join's installed output capacity, then applies the
join packet constructor. A missing child or missing discovery
produces no packet. The rank bound by capacity alone is not
a witness that the discovery exists.

At the root the two child schedules are concatenated with the
same offset rules. These equations compose along the path to the
frame described by a word block. The model and physical layouts
use the same child offsets and the double-tip scratch order.

The root split is exhaustive, including an empty child. For any
`k : Fin M.T`, compare `k.val` with `M.left.T`. If it is smaller,
take the left index with the same value. Otherwise subtract
`M.left.T`; the inequality `k.val < M.left.T + M.right.T` proves
that this is a valid right index. The two embedding equations
recover `k` exactly, and `RootModel.ask_at_left/right` gives its
query. This closes the purely numeric root split. It does not yet
identify a native packet or a physical site. The exact two-block
offset is read directly from `RootModel.T`, `eL` and `eR` in
`SignLogCapNondraw2752.lean`; no run-time or memory figure is claimed.

For fixed completed words, the model also cannot ask the same packet
at two different slots. `RootModel.always_fresh` excludes a repeated
packet at any earlier slot. Given two slots, compare their indices;
one is earlier unless the indices are equal. Applying freshness at
the later slot proves equality. This is the injectivity needed to
invert the completed model query schedule into a packet-to-slot map.
The step is conditional on using the same completed word array for
both requests. Matching that array to the physical execution is still
the installed ordinal gap.

Define `packetSlot` by choosing a slot whose `ask` equals a packet,
if one exists. Slot uniqueness makes this choice equal to every slot
that asks that packet. Conversely, a `some` slot returned by this map
really asks its input packet, so two packets mapped to the same slot
are equal. This supplies a fixed, injective packet-to-site map for the
model schedule. Its option value is `none` on packets outside that
schedule; the physical tip, join and root proof must show that every
fresh read being priced is in the schedule.

For the nondraw portion, combine this inverse with the cylinder
trace: if every next unread physical packet lies in the domain and
equals `M.ask j words` for some completed slot `j`, `packetSlot_at`
tags it and `packetSlot_unique` supplies the static decoder's
injectivity. The generic cylinder theorem then gives a complete
fresh-call trace. This is a conditional adapter, not the missing
physical packet comparison. Root offers use a separate draw site
array and require their own packet-to-site inverse.

The domain input can be a single bound on the actual call list.
`CausalOrdinalTrace.requestPrefix` preserves agreement of each
reached table with the merged cylinder hash, and
`nextUnread_mem_calls` places its next unread query in that actual
call list. Therefore a native timed-footprint theorem covering all
calls by the finite domain supplies the decoder's domain premise at
every reached prefix. This avoids a separate induction over the
ordinal trace for domain coverage.

The `physical_model_site_decode` adapter covers only calls proved to
be present in the completed nondraw `RootModel.ask` schedule. A failed
or refused insertion may issue a packet for which that schedule returns
`none`; the adapter's `matched` premise excludes it. Such a packet
uses the query-labelled auxiliary site of the later total map. The
root offer tape is outside this nondraw model inverse and has a
separate static key inverse. Pricing auxiliary sites and matching
native data calls to model slots remain unit-5 gaps.

The later `totalInstalledPacketSite` supplies the auxiliary site by
using the query itself whenever the data/offer inverse is undefined.
This closes site existence and injectivity for the trace under finite
call coverage. It does not assign the auxiliary request a priced
tree or offer ordinal, so the physical ordinal match remains open.

The installed `UpperModel.model` has atom queries, not physical
`Query` values. For fixed completed words, map each `M.ask j words`
through the injective `Atom.query (load I) k p` packet encoding.
If the mapped physical packet is equal at two slots, injectivity of
the encoding makes their underlying atoms equal, and
`RootModel.ask_unique_slot` makes the slots equal. Choose the unique
slot of a physical query when it lies in this mapped schedule. This
gives a static `Query → Option (Fin M.T)` inverse directly usable by
the installed nondraw model. The atom packet equation at each actual
native tip or join remains the physical ordinal gap; the map alone
does not assert it.

Instantiate the mapped inverse with the actual installed data:
`M := UpperModel.model (layerNumber l) (number (layerNumber l))`
and `packet := Atom.query (load I) (layerNumber l) p`. The existing
`Atom.query_inj` supplies the embedding proof. The resulting
`upperPacketSlot` has type `Query → Option (Fin M.T)` and returns the
slot of any query proved equal to the encoded `M.ask` at that slot.
Its returned slot determines the query uniquely. This gives the
static nondraw site function in the exact installed types, while
the native query-to-`M.ask` equality remains open.

The installed decoder adapter fixes `upperPacketSlot` for the
completed word array. Reached-table agreement plus finite call
coverage excludes packets outside the domain, and
`upperPacketSlot_unique` supplies static-site injectivity. Its only
remaining packet premise is that each next unread nondraw call equals
the encoded `UpperModel.model.ask` at some slot under those same
completed words. A physical tip or join proof must establish this
premise; the adapter names it rather than assuming the certificate.

In a replay under the completed catalogue, the physical tip
header supplies the installed rank. For a double tip the earlier
read already identified the scratch word, so the second packet
uses the same scratch value on both sides. At a join, the
catalogue frontier identifies the operand pair at the physical
output rank. This is the successful lookup needed in the
model's output-slot equation. Applying the fixed atom encoding
then gives the physical query packet. This last comparison uses
the installed frontier invariant, not just the slot count.

An intermediate classifier can use `Atom.query_inj` before proving
model-slot membership. For fixed loaded inputs and place, choose the
unique `Atom` that emits a physical packet if one exists. The
installed `first_query`, `second_query` and `pair_query` lemmas in
`SignLogUpperQueries2752` identify the atom emitted at a valid tip
or join, provided their `Loaded`, `TipAt` or `MatchAt`, and operand
equalities hold. Such an atom is distinct from every completed root
offer packet by `upperAtom_ne_completedOffer`. The remaining model
step is to show that this atom occurs in `M.ask` at the reached
completed slot. This separates physical packet decoding from the
harder frontier/ordinal argument; no numerical estimate is involved.

For that intermediate classifier, define `atomPacketIndex q` by
choosing an atom whose `Atom.query (load I) (layerNumber l) p`
equals `q`, if one exists, and returning `none` otherwise.
`Atom.query_inj` makes every choice equal to a supplied matching
atom. A returned atom emits the query, and one returned atom cannot
label two different queries. For a completed offer packet the index
is `none`: any chosen atom would contradict
`upperAtom_ne_completedOffer`. These are exact inverse laws. They
do not prove that a physical native call is a tip or join, or that
the decoded atom lies in the completed `model.ask` schedule.

At each typed physical case, the inverse gives an immediate Lean
corollary. For `TipAt` and `Loaded`, rewrite the first packet with
`Loaded.first_query` and apply `atomPacketIndex_at` to the `.first`
atom. At a two-hash tip, rewrite the second packet with
`Loaded.second_query` and apply the same inverse law to the `.again`
atom carrying the first answer. At a typed join with its depth,
frame and operand-value equalities, rewrite with
`Loaded.pair_query` and apply the law to the `.merge` atom. These
corollaries show physical packet recognition under the installed
machine predicates. They still leave the comparison from those
atoms to completed model slots, and the proof that every reached
native first read has one of these predicates.
