# Last-level stopping window for the physical Owner trace

Fix a physical level-14 ring for scan `i` with its original `ScanAt`
and count tables. The physical permitted Owner trace can end at a
`Typed` state or at the failure handler `0x8ce8`. In the latter case
it also preserves `LowerFrame` from the actual ring state.

At the handler, take the retry witness from the original ring by
`OwnerStart.from_ring`. Recover the saved Owner place by
`LowerFrame.route.index_word` and the paid count by
`LowerFrame.route.counter` at `0x18d8`. Transport `Both` from the ring:
for each of its bitmap regions use `LowerFrame.route.retry`, and for
the log region use `LowerFrame.log`. The history length is still 14
as a parameter of the witness. With the handler's stack base this
supplies the premises of `SignerLog.Scan.write` for stage `.owner`.
The returned ordinary steps reach `0x1450` while leaving `0x18d8`
unchanged. Its paid value is 15, so the ordinary `slot_steps` take
`retryTarget` to `0x136c`. Appending both ordinary segments keeps
exactly the original timed call list. The rejection-clock lemma then
excludes unchanged-level Ready through this endpoint.

In the Typed case use `A5.packed` from exactly that state. It supplies
an empty stopped request list to a state with `issued = true`.
Unfolding `issued` gives the terminal ECALL, mode one, and result zero.
Every raw continuation of that state is scan-free, for fuel zero by
execution's base case and for successor fuel by `execute_halt`. Convert
the empty stopped prefix to `TimedCalls` and concatenate with arbitrary
fuel at the halt. In particular the Typed state has at least thirteen
further scan-free instructions in the fuel semantics, even if fewer
than thirteen are executed before halt. This meets the padding premise
of the overlapping handoff lemma and excludes Ready through the exact
Typed state at the final checkpoint.

Thus the conditional physical ring-to-stop window has a Typed or
rejection candidate and excludes unchanged-level Ready throughout.
Applying it at the canonical Owner stage additionally requires a
physical launch and startup witness for that very ring. At an immediate
prefix stop the separate prefix lemma applies as before. A nontrivial
canonical adapter must show the attained ring is the physical ring of
the existing paired induction, instead of supplying an unrelated ring
or an arbitrary trace on the isolated model.
