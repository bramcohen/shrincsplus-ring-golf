# Reuse the metered visit and the indexed first pass

On 7f0658ba7 with the strengthened [cycle invariant](MeterJoin2752.md)
in Alias29.U2752.Top.Mem the old fill proof took a pair of children
satisfying only the Fair bound. That cannot establish an exact cycle
claim in general. A one-step no-block record with two cycles meets
Fair but fails the equation. Specialize both children to the metered
induction. The root supplies these witnesses by shape and disjointness.

~~~lean
variable {im : Image} {base b : Word}
theorem visit_priced (c : HT3.Matched.Blocks im b) (T : Leaves) :
    ∀ (S : Shape), Wf S → S.nodes.Nodup →
      Meter.PricedVisit im (TopCombine.loc b 141) T S

theorem fill_run (c : CodeAt im base TopSeek.code) {T : Leaves} {P : Nat} {sl sr : Shape}
    (k : Kids P sl sr) (vl : Meter.PricedVisit im base T sl)
    (vr : Meter.PricedVisit im base T sr) {f : Nat}
    {s : MachineState} {x : Half} {E : Bool} (a : At base T P sl sr E s x) (hr : room sl sr x ≤ f) :
    SimRun im s (fillP P (nextP T sl) (nextP T sr) (f + 1) x)
      (idleV sl sr x + drawPrice sl sr)
      (fun t y c => FillOut base T P sl sr E s t y ∧ Fair c ∧
        Credit (idleV sl sr x + drawPrice sl sr) (idleQ sl sr x) y.1
          (idleV sl sr y.2) (idleQ sl sr y.2) c)

namespace SignerHeap
theorem first_indexed (c : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) (T : Leaves)
    {s : MachineState}
    (a : At (TopCombine.loc b 141) T 1 rootShapes.1 rootShapes.2 false s
      ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩) :
    SimRun im s (firstPass T) rootBound (fun t o _ => RootOut b T s t o ∧ Extra t o)
~~~

Use Meter.visit_priced for visit_priced. Apply Meter.fill_run,
then SimRun.conseq with unchanged allowance. Preserve the output
and the entire credit, projecting ExactCost to Fair for the cost of
this execution. Do the same projection for the state-independent
visit, raising the step allowance by fuel_price_le as before.

For first_indexed take first_metered and project the first conjunct
under the simulation. For the general initial half x use root_metered
with exactly the same HalfIndexed witness, retaining both RootOut
and Extra in that conjunct. No new index construction is needed.

Move the cost definitions below the root in the dependency order.
The wide loop already depends on the first pass through Tips, so the
first pass must not import that loop to obtain the cycle invariant.
Keep the same machine transition statements, block prices and final
root consumers.
