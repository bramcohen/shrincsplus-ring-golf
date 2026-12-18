import Uniform2754OrdinaryHistoryProbeSeamDelay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
variable {X : Type} {p : X → Path} {w : Path} {T U : Finset X} {i j n : ℕ}
  {D : Finset ℤ} {M : ℚ} {y : Site}
theorem reachedPin (h : Full2754.InteriorClub p w U i j M)
    (r : reach p w U i j D) (small : n ≤ 8) (front : n=8 ∨ frontier w n y)
    (sub : T ⊆ U) (live : T.Nonempty) (pin : ∀ a ∈ T,(p a).site (36+n)=y) :
    Reentry.Sparse p blank T (36+n) (fee i j D M true) := by
  obtain ⟨a,ha⟩ := live
  have k := h.first
  have l := h.width
  have e : n=8 ∨ frontier w n ((p a).site (36+n)) := by rw [pin a ha];exact front
  by_cases hx : 0 ∈ D
  · simp only [fee,if_true,if_pos hx]
    apply h.returnSite sub pin (by omega)
    unfold lag
    rcases e with e|e
    · omega
    obtain ⟨x,m,sm⟩ := h.mark (sub ha)
    have u := delay e k m sm l
    omega
  simp only [fee,if_true,if_neg hx]
  have g := positive h r hx
  apply g.returnSite sub pin (by omega)
  unfold Full2754.Positive.lag
  rcases e with e|e
  · omega
  obtain ⟨x,m,sm,ne⟩ := g.mark (sub ha)
  have u := delay e k m sm l
  have z := mt u.2 ne
  omega
#print axioms reachedPin
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
