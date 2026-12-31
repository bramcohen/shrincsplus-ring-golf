# Winning verifier at the unrestricted grid hash

For 5.8.1–2 use the opens of ReaderWinningWalk2752,
Uniform2752NonceScope and Uniform2752NonceDraw at 16bdc0301.
The following is the required local theorem in VerifierRelease.
Write Trial and programs for the CappedWriter names.

~~~lean
theorem won_grid (w : Trial Empty) {D : Finset Query} {H : Hash}
    (key : w.pk = (evalWithAnswerFn w.h (programs .keygen w.sk)).getD 0)
    (keep : w.Keep)
    (same : ∀ q ∈ D, H q = w.h q)
    (sub : rawScope w.sk w.tree ⊆ D)
    (agree : real programs w.sk H w.p w.tree w.N =
      Run w.p w.tree w.x w.N) :
    Won programs w.sk H w.pk (Run w.p w.tree w.x w.N).1.2
~~~

Watch the four initial queries. Trial.tree is just pad applied to
Trial.raw. In Uniform2752ReaderService, priced adds four reads
outside that pad. For a done tree the first raw command is done
and the tree with the extra prefix starts with ask. Thus a direct
rewrite by equality of these trees would be false. Use won_compile
and the actual padding, leaving the four extra reads to the panel
comparison where they occur.

## Keep and the restricted execution

By honest_outputs on SignerLog.sub, w.cover and keep.1 at any
message (take zero), obtain keygen success at some pk. Rewrite
key by this equality and reduce getD to identify pk with w.pk.
Use KeygenFloor.hkg of Uniform2752KeygenPrefix at w.h,w.sk.
SignerLog.sub_eq is reflexive, hence the 380724 bound applies and
the verifier equality at every argument is rfl as well. Apply
capped_floor with physicalBootGoal from SignLogBootComplete2752
and the same coverage and no-failure premises. It gives 3217187
at every message. This implies both the unit floor and PaidIssues
at 3115008 for the restricted hash, even without inspecting the
membership argument.

Take u = w.raw and t = w.tree. Apply counted at w.h with keep.2,
the key equation, and those two floors. Thus Raw.eval at t wins,
and the event length plus 102178 per issue is bounded by w.N.
By walk_done at that length bound, as in Trial.terminal, the
restricted real history at w.N is exactly

    (events programs w.sk w.h t).reverse.

Apply scopeWalk with same and sub at w.N and use agree to identify
this history with the displayed Run history es. By padded on u
with the restricted PaidIssues and then Preserves.reverse we get
Preserves (events programs w.sk w.h u) es. The first conclusion
of ReaderWriterTrace.trace identifies the winning bit at u.
This reasoning covers executions with zero sign commands.

## Change the hash before extracting the machine

The following two elementary inductions suffice.

* rawScope sk u ⊆ rawScope sk (pad j B u). First prove inclusion
  in the scope after reads j by induction on the length. At a
  successor insert the old membership in the union with answer
  zero, since the continuation ignores that answer. In the raw
  induction done is empty. For ask keep the head and send each
  continuation membership through the induction hypothesis at
  the same answer. For sign retain signScope and apply the
  corresponding hypothesis to each response, then apply the
  reads inclusion around the entire sign.
* For any r with rawScope w.sk r ⊆ D, Raw.eval at H and w.h
  agrees on its Boolean and its event list. For done both
  claims reduce. For ask use same at the inserted head and enter
  the common continuation using its union inclusion. Prepend the
  common read. For sign use calls_subset_footprint and signScope
  to apply eval_on_calls as in scopeStep. Enter the continuation
  at this common response, then prepend the same issue. These
  projections of Raw.eval do not use the call count.

Apply the second result to u using the first and sub. Transfer
the win and the left list in Preserves to H. Use won_compile at
H with tp = w.c and adv = underCap w.adv (w.Q−2). Its issues
argument is the issues projection. Its reads argument at q is
subset applied to Event.read q (H q). The verifier equality is
the one checked above. This yields the claimed existential with
needs d w.pk and the actual full-hash signing answers. There is
no need to transport an arbitrary Decoded or its proof fields
between oracles.

## Use at the population

At runTrial with drawKey the premise key is reflexive by actualKey,
lastTableAt and the trial projections. For H take the unrestricted
grid destination. Use OnDraw.hash and the usable branch of
Draw.lastTable as in drawCoupled to obtain same, and OnDraw.domain
for sub. Rewrite by OnDraw.size, seed, service, tree and labels
to obtain agree from the end case of the premise through N in
ReleaseChoice at ea77c7f58. Keep is exactly the restricted trial
premise. This proves the Machine component of local supply.

The verifier read order follows the actual hashTree. In read_of_list
strengthen membership to list equality with the map
q ↦ Event.read q (H q) on queryList. The pure case is empty.
At a query bind both sides cons this read before the induction
hypothesis at H q. passing_list identifies the ordered verifier
queries. The winning finish log supplies this suffix of the raw
execution. Padding adds reads before issues, preserving the order
of the original list by the cons and replicate clauses of expand.
Reverse only when passing to the Run history. Machine.actual needs
only membership, already proved by machine_of_replay. The remaining
Installed fields, in particular the physical writer and alarm,
are separate.
