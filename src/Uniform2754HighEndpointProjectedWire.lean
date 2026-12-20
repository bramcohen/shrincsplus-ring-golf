import Uniform2754HighEndpointCellReview
import Uniform2754WorkerPriceBooked

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

/-! `ProjectedSound` for the price table's projected cells, from the per-cell inputs (UNTESTED).
`CellInputs` lists exactly what `cell_le_review` needs at each projected cell: the cell weight in
`[0, T]`, the nonnegative moment row, and the event `A` with `seen`, `needed`, the per-size payment
`pay` through the review's role counts `roleG`, and the moment cap `upper`.  Everything else of
`ProjectedSound` is proved here, so the remaining modelling content is the single hypothesis. -/

def CellInputs : Prop :=
  ∀ (k : Fin 3) (e j : ℕ) (m : Fin 9), Link.Cell k e j m →
    _root_.Uniform2754.PriceBridge.proj k (e+1) j m →
    0 ≤ Link.cellWeight k e j ∧
    Link.cellWeight k e j ≤ _root_.Uniform2754.PriceBridge.T k (e+1) j ∧
    (∀ kk ≤ e + 1, 0 ≤ _root_.Uniform2754.PriceBridge.M k (e+1) j kk) ∧
    ∃ (A : Ticket → Bucket (e+1) → Prop) (F : Ticket → ℕ → ℚ),
      (∀ b, Exposed k (j+1) (fun x => A x b)) ∧
      (∀ b x, completeClass j (min 11 (45 - j)) (min_le_left ..) m k (e+1) b x → A x b) ∧
      (∀ x s, s ∈ sizes (e+1) (min 11 (45 - j)) m →
        probability (bySize k x j (min 11 (45 - j)) s (A x)) ≤
          ∑ c' ∈ range 3, ∑ kk ∈ range (e+1+1), roleG s c' kk * F x kk / 1024^c') ∧
      (∀ d ≤ e + 1, Load.unitCap k * avg (fun x => F x d) ≤
          _root_.Uniform2754.PriceBridge.M k (e+1) j d)

theorem projectedSound_of_inputs (hI : CellInputs) :
    Link.ProjectedSound _root_.Uniform2754.PriceBridge.proj
      _root_.Uniform2754.PriceBridge.T _root_.Uniform2754.PriceBridge.M := by
  intro k e j m hc hp
  obtain ⟨hw0, hwT, Mnn, A, F, seen, needed, pay, upper⟩ := hI k e j m hc hp
  have hj : j < 46 := by
    have := _root_.Uniform2754.PriceBridge.proj_bounds hp
    omega
  exact cell_le_review hj (min_le_left ..) m seen needed F _ Mnn pay upper _ _ hw0 hwT

#print axioms projectedSound_of_inputs
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
