# Recover the canonical top return witness at a live cut

At a live canonical cut, `live_root_selected` supplies a root pair
`p` for the actual fixed answer function. The tree in `treeK` is the
evaluated `topCall` state by `keyed_top_state`, and `markK_eq`
identifies the corresponding `Signer.TopTokens.mark p`.

To obtain `BootProof.Returned` for that very state, take the priced
path with `BootProof.pricedReturn`. It provides the fixed budget and
an endpoint at `0x1010`. The ordered physical top walk from the same
entry is available from `signer_seek` followed by `top_path`, as in
`top_call_trace_with_boot`. `Path.priced` or
`SignerHeap.returned_path` bounds its exact instruction length using
the priced path and the common return PC. This use does not compare
only exit statuses: the path reaches the first actual `0x1010`, with
the returned machine state and ordered query list.

The returned-path theorem also provides `Chosen`, its actual chosen
pair, and the preserved `Front` of the tagged outcome. Apply
`BootProof.top_of_front` to obtain `TopBack` and `BootSpan`.
`topCut` and the `either` used by `Returned` are the same predicate
`pc = 0x11cc ∨ pc = 0x1238`. Therefore the ordered walk's
`observed` and `trace` fields supply `Returned.of_top_back` directly.
To identify its endpoint with `treeK`, convert the walk to the
`returnedPC` stopped prefix by its `LivePath`, and use `Prefix.finish`
at `CYCLE_LIMIT`. The first equality is with the actual `topCall`
state, and `keyed_top_state` identifies it with `treeK`.

At this returned witness, the existing proofs of `initialB` and
`initialKept` construct `OwnerStartup` and `Started` from `Returned.boot`
and `boot_front`. Expose those two witnesses if the A5 `Paid` record
needs them at a later cut. `initialKept` also identifies the initial
retained bank. None of these boot facts alone transports that bank
to a later least cut. That transport still needs exact timed scan
edges that carry `BankFrom` across all intervening skips and paid
failures. `ExitLink` only equates exit statuses and cannot identify
those intermediate states. For example, two states with the same
halt instruction and exit registers can differ in an unused register
while their full exit functions agree at every fuel.
