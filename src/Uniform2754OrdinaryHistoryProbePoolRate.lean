import Uniform2754OrdinaryHistoryProbePoolIndex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


variable {J N X : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    {p : X → Path} {v : J → ℚ} {r : Routing J} {d : Targets J}
    (j0 : J) (a : Aligned d v r) (tot : ∑ j,v j=1)
    (m : SampleIndex → ℚ) (C : ∀ t,N → Center.Row p (target d t))
    (mass : ∀ t,m t * Center.total (C t)=scale (Fintype.card N))
include a tot mass


theorem sampleRate (k : ℕ) (size : Fintype.card N + k ≤ 78) :
    atRate radius (fun i => ∑ z : SampleIndex × (N → Rim.Draw J), ∑ b,
        (m z.1 * Rim.drawMass v z.2) * Center.total (C z.1) *
        moment j0 v (recorded (target d z.1) (routed r z.1) (twoMenu (target d z.1)))
          (Center.rest (routed r z.1) (twoMenu (target d z.1))
            (fun u => (z.2 u).1) (fun u => (z.2 u).2)
            (target d z.1) b) i) k = RimArithmetic.transfer (Fintype.card N) k := by
  refine Eq.trans (Rim.independent v j0 tot radius m (target d) (routed r)
    (fun t => twoMenu (target d t)) (fun t => twoNeed _) C k) ?_
  rw [samples a tot _ k size]
  apply sum_congr rfl
  intro t _
  rw [mass]
  rfl

#print axioms sampleRate
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
