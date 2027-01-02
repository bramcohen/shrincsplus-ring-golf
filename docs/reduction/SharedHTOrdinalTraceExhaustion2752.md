# Exhaust the physical ordinal trace in first-read order

Fix a finite signing computation, its actual hash (h), and a
partially known table. The initial table agrees with (h).
Let (L) be the ordered list of first reads of the actual call
list, omitting packets already known at entry. For a reached
known table (K), let (R(K)) be the analogous first-read list
of the same actual call list relative to (K).

A labelled prefix has an underlying packet list (P). Maintain
(P mathbin{+!!+} R(K)=L) and agreement of (K) with (h).
Both hold at the empty prefix. If `nextUnread K` returns (q),
the first unread specification writes the actual call list as
a known prefix, followed by (q), followed by a suffix.
Learning (h(q)) skips exactly that first occurrence in the
first-read scan. It also skips all later occurrences of (q),
which the original scan already skipped after that first read.
Thus (R(K)=q::R(K[qmapsto h(q)])).

The native decoder must supply an unread cylinder coordinate and
a site for this (q). It must also show that the site has not
appeared in the labelled prefix. Give these as a single step
hypothesis. Extend the trace by that labelled read, and update
the known table with the actual answer. The prefix equation
becomes the previous equation with the leading element of the
remaining list moved to the end of (P). The known table
continues to agree with (h). The length of the remaining list
strictly decreases.

Induction on that length gives a labelled trace ending at a
table with no next unread packet. At this endpoint every actual
call is already known, by `nextUnread_spec`, so the remaining
list is empty and the projected trace is exactly (L).
Its length is at most the raw call count because the list
filtering recursion retains at most one input item at each
position. An independent site cap can further bound its length
to the ordinal exchange's fuel.

This argument leaves the physical site validation local to each
next unread call. Earlier reads from the cylinder and later
rereads are handled by the known table, so neither of those
cases requires a new site.

## Reachable-table support for the decoder

The `nextUnread_spec` theorem supplies two facts whenever a reached
table agrees with the actual hash and `nextUnread` returns `some q`.
First, the actual call list contains `q`. Second, the reached table
has `none` at `q`. A trace step only changes the answer at such a
missing packet, so every `some` entry of the initial known table is
preserved by induction through the trace. In particular, the
`cylinderKnown` entries on the already observed set remain known.
The next unread packet cannot be in that set.

The `CausalOrdinalTrace.snoc` constructor also requires each new
site to be absent from all preceding sites. Induction gives a
duplicate-free list of projected sites. Its length is at most the
cardinality of a finite site type. Together with the existing
`CausalOrdinalTrace.complete` bound by the raw call-list length,
this supplies the two generic fuel bounds without a new numerical
assumption.

These lemmas do not identify a physical read site. The remaining
unit-4 decoder gap is to map the first native unread call to an
`Unread` packet and a site, and to prove that its site is fresh at
each reached prefix. Unit 5 must then align that site with the
completed model slot. Neither gap is discharged by the generic
trace exhaustion theorem alone.

## A sufficient condition for site freshness

At a reached prefix, `CausalOrdinalTrace.requestPrefix` says every
packet already in the prefix has a recorded answer in the current
known table. Suppose a decoder is stable on those packet/site pairs
at this table, and suppose two packets that decode to the same site
at this table must be equal. If the next unread packet decoded to an
earlier site, stability and site uniqueness would identify it with
an earlier packet. This contradicts the `none` answer supplied by
`nextUnread_spec`. Thus the site is fresh. The proof is generic and
does not assert stability or uniqueness for the physical signer;
their installed tip, join and root cases are part of unit 5.

`physicalSiteDecode_of_stable` makes this sufficient condition precise for
the actual merged cylinder. Its inputs are: every next unread packet lies in
the finite domain; it has an installed site; previously labelled packets keep
their site at the reached table; and a site identifies at most one packet at
that table. The reached trace then rules out the initial observed set and
proves that the decoded site is fresh. Together with
`cylinder_ordinal_complete`, the only remaining unit-4 premises are those
four concrete physical properties. The domain premise should follow from the
native timed footprint; the tip, join and root packet identities and site
stability are still gaps. These are logical implications, with no measured
run time or size figure claimed.

There is a useful special case when the site map is a fixed function of the
packet. Every trace constructor stores the equation for its packet and site;
an induction on the trace shows that these equations still hold for every
earlier packet, because the map does not change with the known table. Then
packet-to-site injectivity and the known answer at every earlier packet
give freshness. The native `nativeSiteDecoder` itself is **not** such a map:
after learning an earlier packet it filters that packet out as no longer the
next unread one. It supplies the physical state for the current request.
The static site map must instead be justified from the installed canonical
tip, join and root packet schedule. This is an explicit unit-5 gap.

For the trace-exhaustion stage alone, choose the packet itself as the
site: `I := Query` and `site known q := some q`. This map is static and
injective. For every reached table, `requestPrefix` preserves agreement
with the merged cylinder hash. `nextUnread_mem_calls` then puts the next
missing packet in the actual call list. If that call list is covered by
the finite domain, the packet is an unread coordinate; preservation of
the initial table excludes the observed coordinates. The static-site
lemma proves freshness, so `cylinder_ordinal_complete` yields a trace
whose packet projection is exactly `freshRequests`, with length at most
the actual call-list length. These are exact symbolic equalities and
inequalities, not timing estimates. The finite-domain call coverage
remains a named premise; `native_timed_queries_in_domain` is its
intended physical source. Mapping the query-labelled trace to the
installed model's ordinal sites remains the unit-5 gap.

For an installed timed segment, `TimedCalls h im s t qs` supplies a raw
fuel `n` and an exact call decomposition for every continuation fuel.
At continuation fuel zero the tail has no calls, so the actual call
list of `execute im n s` is exactly `qs`. If every packet of `qs` is
in the finite domain, the query-labelled theorem applies at that
fuel and yields the exhausted trace for the physical segment. The
existing `native_timed_queries_in_domain` proves that domain premise
when the signer footprint is covered. Both `n` and the trace length
bound are exact witness values; no measured run time is asserted.

At a signer stage, specialize the segment to `image`, initial state
`runState sub sk (m,g) a`, and `g = mergeCyl S v z`. An open stage
entry and `FreshCut.Covered D sk m`, together with the installed
termination theorem, are exactly the inputs of
`native_timed_queries_in_domain`. It proves membership in `D` for
each packet of the timed `qs` without inspecting the packet format.
Substitute that result into the timed trace theorem. This discharges
the domain premise at the physical signer interface, leaving the
`TimedCalls` witness supplied by the stage tape and the separate
packet-to-model-site match.

## Total static sites for all first reads

The partial combined map `installedPacketSite` identifies completed
nondraw and root-offer packets but returns `none` for other packets.
Extend its site type to `(Fin U.T ⊕ Index) ⊕ Query`. If the partial
map returns a site, use the left constructor; otherwise use the
packet itself in the right constructor. Every query has a site.
If two queries have the same left site, the existing
`installedPacketSite_unique` makes them equal. If they have the same
right site, equality follows from equality of those query labels.
The two constructors cannot coincide. Thus the extended map is a
fixed injective site assignment without any physical packet-format
premise.

Use `physicalSiteDecode_of_static` with this total map. Finite call
coverage yields the unread coordinate through `nextUnread_mem_calls`;
the total map supplies the tag; injectivity supplies freshness.
`cylinder_ordinal_complete` then exhausts every first read, including
builder and refused requests, while retaining data and offer labels
where those partial decoders recognize the query. The fallback does
not claim a priced tree or offer ordinal. For the probability bound,
the actual priced requests still need to be shown to land in the
left sites, and the physical tape must distinguish auxiliary reads.
No numerical estimate is asserted by this site completion.

For an actual `TimedCalls` segment, specialize the total-site theorem
at the tape's raw fuel. Its zero-continuation decomposition gives the
exact call list `qs`, so membership of `qs` in the finite domain
supplies the `callDomain` premise. The resulting trace has the same
unfinished endpoint, covers every first read in `qs`, and carries a
data, offer, or auxiliary site on each occurrence. The trace length
bound is the exact `qs.length`; it is not a measured execution-time
figure. The physical signer footprint can supply the domain
membership exactly as in `shared_timed_query_trace_complete`.

`SignLogCapMomentNativeQueryTrace2752` records the timed segment
specialization as `timed_query_trace_complete`. Its only domain input
is membership of the actual call list in the finite query set; this
remains a separate physical footprint premise.
Its import of `TimedCalls` uses the small core module, leaving the
proved timed adapter independent of the offer-trace construction.

The Lean trace modules use `Uniform2752.Asked.calls` explicitly for
the ordered `List Query` at each raw execution. This is the same list
used in the equations above; qualification resolves the competing
numeric `Alias29.Contest.calls` name without changing a premise.
