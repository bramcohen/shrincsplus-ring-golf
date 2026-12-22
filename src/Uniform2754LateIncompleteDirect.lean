import Uniform2754LateIncompleteBudget
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace SheetMass

open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}

open Forest Forest.Walk

variable {g : ℕ} {y : ℤ} {p : ℚ}

open Arrival
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census

def DirectOpen (c : PooledRows.Cell) (j : ℕ) (M : ℕ → ℚ) : Prop :=
  (∀ t ≤ c.2.val+1, 0 ≤ M t) ∧
  ∀ g ∈ Icc 1 (c.2.val+1), ∀ L : Finset Boundary,
    captures c.1 (c.2.val+1) j g (L.filter (listedBoundary (c.2.val+1))) →
    occurrenceCost (byWidth j g) c.1 (c.2.val+1) ≤
      (∑ u ∈ L, gapAmount g (confined (c.2.val+1) M) u) * leafFactor (c.2.val+1) (j+1)

/-- A per-boundary price can be used even when it does not bound each
profile mass separately. -/
theorem directGap (j : ℕ) (M : PooledRows.Cell → ℕ → ℚ)
    (paid : ∀ c ∈ PooledRows.upperCells, DirectOpen c j (M c))
    (A : ℚ) (hn : 0 ≤ A)
    (upper : ∀ t ≤ 28, fullEnvelope j M t * 134^t ≤ A)
    (g : ℕ) (hg : g ∈ Icc 1 28) :
    (∑ x ∈ PooledRows.eligible g, PooledRows.openItem j g x) ≤
      simplePrice A g * Sides.cost g := by
  obtain ⟨s,e⟩ := Sides.sides g hg
  rw [e]
  have sub : PooledRows.eligible g ⊆ PooledRows.upperCells := filter_subset _ _
  refine forwardCharge (PooledRows.eligible g) (fun c => confined (c.2.val+1) (M c))
    (openWeight j) (PooledRows.openItem j g) (mem_Icc.mp hg).1 s.left s.right
    (by unfold simplePrice; positivity) ?_ ?_
  · intro d
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (simpleBound _ hn g d)
    unfold gapShifted Tilt.binomial
    refine div_le_div_of_nonneg_right (sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)) (by positivity)
    dsimp only
    by_cases h : d+r ≤ 28
    · rw [show confined 28 (fun t => A / 134^t) (d+r) = A / 134^(d+r) from if_pos h]
      refine le_trans (sum_le_sum_of_subset_of_nonneg sub ?_)
        ((le_div_iff₀ (by positivity : (0:ℚ) < 134^(d+r))).mpr (upper _ h))
      intro c hc _
      refine mul_nonneg ?_ ?_
      · unfold openWeight Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.scale
          Load.commonPrice Load.common leafFactor
        positivity
      unfold confined
      split
      · exact (paid c hc).1 _ (by assumption)
      exact le_rfl
    rw [show confined 28 (fun t => A / 134^t) (d+r) = 0 from if_neg h]
    apply le_of_eq
    apply sum_eq_zero
    intro c _
    rw [show confined (c.2.val+1) (M c) (d+r) = 0 from if_neg (by omega),mul_zero]
  intro L hL c hc
  have ge := (mem_filter.mp hc).2
  have step := (paid c (sub hc)).2 g (mem_Icc.mpr ⟨(mem_Icc.mp hg).1,ge⟩) L
    (hL _ (by omega) c.1 j)
  unfold PooledRows.openItem openWeight
  rw [mul_assoc,mul_comm (leafFactor _ _)]
  exact mul_le_mul_of_nonneg_left step (by
    unfold Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.scale Load.commonPrice Load.common
    positivity)
#print axioms directGap
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
