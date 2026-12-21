import Uniform2754IncompleteSideFlagKey
import Uniform2754IncompleteSideFlagEvidence
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
namespace FlagWeights
open _root_.Uniform2754.SideEval.Wide
set_option maxHeartbeats 700000
set_option maxRecDepth 24000

theorem offer {s : Four.Spec} {v n q h c : ℕ} (E : s.Evidence v)
    (age : s.age ≤ n) (ht : h ≤ s.h) (cap : c ≤ s.cap)
    (width : (s.L:ℤ)*size h ≤ 2048) :
    ∃ a : _root_.Uniform2754.IncompleteRows.Primary, StartChoice n q s.L h c a ∧
      ∀ M, a.mass M q c ≤ (v:ℚ≥0) / 2^152 * premium M q c ((s.p:ℚ≥0)/(1000:ℚ≥0)) := by
  obtain ⟨R,T,eq⟩ := E.runs
  have price : (⟨s.price,(Four.Spec.positive E.valid).le⟩ : ℚ≥0) = (s.p:ℚ≥0)/(1000:ℚ≥0) := by
    ext
    simp [Four.Spec.price]
  rw [←eq,←price]
  exact (key R T E.valid E.lo E.hi E.last).offer E.lo age ht cap width

#print axioms offer
end FlagWeights
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
