# Recover the ordered queries of a physical HT3 chain

This is the chain part of SignLogHT3LeafSeek2752, in service of the
first-return TopAgreement. Work on the signer's leaf image and fix h.
Write Q(s,n) for the ordered calls of execute Signer.image n s.

For a Chain .sign h s u f g d t, f < 412 and d < 22, assume
Context t f d es and NodeRegs t x13 x14 x15 x as in HT3Marks.on_chain.
The target is

```lean
CallTrace .sign h t u (LeafAll.instr .sign d)
  (calls h (Top.chain f d es 0 (Top.width d - 1) x))
```

The ordinary setupRun can be prepended without changing this list.

* For Retained.Trace h s t n, the zero-fuel evaluation of its Runs
  witness identifies t and CallTrace.of_run splits Q(s,n+m) as
  Q(s,n) ++ Q(t,m). For a Runs witness with b compressions the length
  of Q(s,n) is at most b by execute_compressions, compBlocks_eq_calls_add
  and SignFloor.length_calls. This uses the full query length charge.
* At an AtMark source with k < last d, use prepare up to the header.
  The ordinary header_tree steps reach the actual ECALL. Packet.query
  identifies its input with stepQuery f d k es x. The 19-step
  answer_packet run charges exactly one compression, so CallTrace.single
  gives the singleton list on this whole fragment. No assertion about
  the number of calls in prepare is required. Split at the header to
  get singleton inclusion in the round by ordered sublist.
* For k+n = last d prove ordered inclusion of the n ideal calls in
  Q(s,Fold.total (Retained.price d) k n + 15). At zero the ideal
  chain is pure. At a successor take the actual endpoint of HT3Marks.round
  as the next source. Its Range.trace has precisely the round length
  used in the preceding inclusion. Concatenation, followed by append
  of sublists, yields the step with the updated node advance h f d k es x.
  This proof does not need to identify the endpoint of the auxiliary
  answer_packet with the next source. Both lists for the round start
  at the same source and use the same fuel.
* At k = 0 use Retained.prices to rewrite the fuel to LeafAll.instr.
  The ideal list has length last d by induction, and q.body charges
  exactly last d. Ordered inclusion with the reverse length bound is
  equality. Apply CallTrace.of_run to q.body and rewrite the list.
  This accounts for every call, including repeats and any potential
  calls hidden by the preparation and terminal witnesses.
