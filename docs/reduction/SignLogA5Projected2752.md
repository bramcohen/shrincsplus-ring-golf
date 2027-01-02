# Lower returns at an independently chosen hash

The physical call has already reached s. Keep x.h as the oracle in
Paid, Launch, the earlier history and the startup state x.v. Quantify
a fresh f : Hash for the three runs from this boundary. In namespace
SignerLog.Scan.TargetStages.Retry.A5 the producer statement is

    LowerReturns x d w l y u s :=
      Launch x d w → Entry x d w l y u s → ∀ f : Hash,
        ∃ t i qs, Prefix image f (stop l) s t i ∧
          i + Retry.allowance x.p l ≤ reportSteps l ∧
          Report retryExtra x.p l s t ∧ Preserved s t ∧ TopBank t ∧
          heapAllowed x.p l qs ∧ AlignedAt f x l y t qs.

Here AlignedAt is exactly Aligned with every prefix, trace and
Selected evaluated at f, with x.v held fixed. In particular the hit
uses the same qs at baseAt x.p l and chosenAt x.p l. Neither the
preliminary prefix from u nor the launch is evaluated at f.

The projection to the existing interface is

    reportsAtHash (out : LowerReturns x d w l y u s)
      (launch : Launch x d w) (entry : Entry x d w l y u s) (f : Hash) :
      Reports f x.v s l y x.p (baseAt x.p l) (chosenAt x.p l) (reportSteps l).

Apply reports_of_matched to entry.req, the physical prefix, report and
cost. In the zero branch forget the empty-suffix trace component and
retain the actual base endpoint. In the one branch take qs twice with
identity membership and the retained SameCells of the selected endpoint.
For HT0 specialize f to rowHash x.p .ht0 ref. No equality of f and x.h
is required, including on the set of permitted queries. No execution
before s is replayed. Conversely f = x.h recovers productOfReturns by
definition. These are projections of a producer obligation, not an
assumption that projecting a hash preserves an arbitrary earlier state.

To construct the producer, the setup and row parameters depend only on
the entry reads and the startup data. Use f uniformly in both builders,
the common triple list, the tagged heap descent and each callback. An
equal query therefore has equal answer. In particular an off-row answer
replaced by the projection cannot invalidate this comparison. Return
alignment needs the actual paired heap result and current cell bounds,
which remain separate construction obligations.
