import PriceBounds
namespace Short2755.Primary.Grid.Join.CoverageSplit
open Windows Credit Coverage ShrincsGolfCandidate.CodeW Measure
set_option maxHeartbeats 6000000
noncomputable section

-- For the same plan, choose either the detailed split or the pooled
-- increment. No independence of the two estimates is required.
def Plan.price (a : Plan) :=
  min a.rows (∑ i, a.weights i * umean (Fin (load i) → Choice) (a.family.cost i))

structure Evidence (w : Row) (a : Plan) where
  base : ℤ
  remaining : ℤ
  option : (base,remaining) ∈ schedule w
  assigned : ℚ
  unassigned : ℚ
  split : a.price + a.extra ≤ assigned + unassigned
  assignedBound : assigned ≤ (base : ℚ)/10^9 * (part true w).m
  residualBound : unassigned ≤ (remaining : ℚ)/10^9 * (part true w).m
  inactiveMean : Measure.A a.back ≤ (part false w).m
  inactiveHeavy : Measure.B a.back ≤ (part false w).h
  inactiveLight : Measure.C a.back / (4*d .equal) ≤ (part false w).l
  inactiveOff : Measure.E a.back ≤ (part false w).v
  activeMean : (∑ i, a.weights i * umean (Fin (load i) → Choice)
    (Measure.amount (layer i))) + a.extra ≤ Flex.ratio * (part true w).m

theorem priced {w : Row} (hw : w ∈ tightTable) {a : Plan} (x : Evidence w a) :
    CheckedPlan w a := by
  refine ⟨x.inactiveMean,x.inactiveHeavy,x.inactiveLight,x.inactiveOff,x.activeMean,?_⟩
  have v := x.split.trans (funds hw x.option x.assignedBound x.residualBound)
  exact min_le_iff.mp (le_sub_iff_add_le.mpr v)

theorem scheduled (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (a : Row → Plan)
    (costs : ∀ w ∈ tightTable, Nonempty (Evidence w (a w)))
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      RateAudit.Evidence q p w ((a w).raw w)) :
    p ≤ q * (Flex.tighter/2^127) := by
  apply close q low high p a _ game
  intro w hw
  obtain ⟨x⟩ := costs w hw
  exact priced hw x
#print axioms priced
#print axioms scheduled
end
end Short2755.Primary.Grid.Join.CoverageSplit
