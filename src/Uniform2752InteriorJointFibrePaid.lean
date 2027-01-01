import Uniform2752InteriorJointFibreIntervals
import Uniform2752InteriorJointHistoryPrefix
import Uniform2752InteriorJointFlagProjection
import Uniform2752InteriorJointBits

/-! JointFibrePaid2752. Fallback-normalized `Histories` on `RecordKey`,
`meanPaid` integration with `M3`'s `physicalGeometry` + staged budget (`M8`),
and accepted-column `orderedCount` summation for `6.2.2.10`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.GuardMask PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites RootElim
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

variable {k : Fin 3} {q : ℕ}

/-- Canonical fallback label `0 : Fin q` when `4 ≤ q`. -/
def fallbackLabel (lo : 4 ≤ q) : Fin q := ⟨0, by omega⟩

/-- Fallback-normalized `Histories` on `RecordKey M I_roots (fallbackLabel lo)`. -/
def fibreHistories {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    (lo : 4 ≤ q) {M : Model ι ρ} {I_roots : Finset ρ}
    (W : Finset (Model.RecordKey M I_roots (fallbackLabel lo)))
    (src : ∀ x ∈ W, x.plan.Sources)
    (base : Model.RecordKey M I_roots (fallbackLabel lo) → ι → ℚ)
    (pos : ∀ x ∈ W, ∀ j, 0 ≤ base x j) :
    M.Histories I_roots (Model.RecordKey M I_roots (fallbackLabel lo)) (Fin q) :=
  Model.RecordKey.histories W src base pos

/-- Inner fiber sum bound combining `meanPaid`, `M3`'s `PhysicalPrefixSpec`
(`physicalGeometry`), and a staged total budget `M.total I_roots b ≤ cap`
(supplied by `M8` / `discountedMass`). -/
theorem fibreSumPaid {ι ρ Ω : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    [Fintype Ω] {M : Model ι ρ} {I_roots : Finset ρ} {H : ρ → ℚ} {P b : ι → ℚ}
    (lo : 4 ≤ q) (D : M.Histories I_roots Ω (Fin q))
    (p : Ω → ι → ℚ) (A : Ω → ℚ) (common cap : ℚ) (nn : 0 ≤ common)
    (off : ∀ x ∉ D.W, A x = 0)
    (price : ∀ x ∈ D.W, A x ≤ common *
      ((∏ s ∈ I_roots, M.κ s ((D.plan x).terms s)) * ∏ y ∈ (D.plan x).present, p x y))
    (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y)
    (spec : D.PhysicalPrefixSpec b)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y)
    (budget : M.total I_roots b ≤ cap) :
    ∑ x, A x ≤ common * cap :=
  meanPaid D (fallbackLabel lo) p A common cap nn off price h b0
    (D.physicalGeometry spec) hit budget

/-- Exact cardinality of accepted columns `t : Columns n o` with `accepts o t = 1`. -/
theorem acceptedColumnCard (n : ℕ) (o : Offsets) :
    ((univ : Finset (Columns n o)).filter (fun t => accepts o t = 1)).card =
      orderedCount n o.2 := by
  rw [← sumAccepts n o, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rcases scoreBinary (outerMask t.1) (List.ofFn fun i => (o.2 i, t.2.2 i))
    (orTuple (centerMask t.1) t.2.1) with h0 | h1
  · change accepts o t = 0 at h0
    simp [h0]
  · change accepts o t = 1 at h1
    simp [h1]

/-- Summing a uniform per-accepted-column bound `P` over all accepted columns
gives the `orderedCount`-scaled `pinnedTotal` bound. -/
theorem pinnedTotalBound (S : Source k q) (c : Case) (u : Trace11)
    (I : Finset (Fin q)) (o : Offsets) (P : ℚ)
    (col : ∀ t : Columns (finalState u).2.2.1.val o, accepts o t = 1 →
      (∑ f, startMean k I (forcedDraw S c u (I, o) t f)) ≤ P) :
    pinnedTotal S c u I o ≤ (orderedCount (finalState u).2.2.1.val o.2 : ℚ) * P := by
  unfold pinnedTotal
  calc
    (∑ t ∈ univ.filter (fun t : Columns (finalState u).2.2.1.val o => accepts o t = 1),
      ∑ f, startMean k I (forcedDraw S c u (I, o) t f))
      ≤ ∑ _t ∈ univ.filter (fun t : Columns (finalState u).2.2.1.val o => accepts o t = 1), P :=
        sum_le_sum fun t ht => col t (mem_filter.mp ht).2
    _ = ((univ.filter (fun t : Columns (finalState u).2.2.1.val o => accepts o t = 1)).card : ℚ) * P := by
        rw [sum_const, nsmul_eq_mul]
    _ = (orderedCount (finalState u).2.2.1.val o.2 : ℚ) * P := by
        rw [acceptedColumnCard]

#print axioms fallbackLabel
#print axioms fibreHistories
#print axioms fibreSumPaid
#print axioms acceptedColumnCard
#print axioms pinnedTotalBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
