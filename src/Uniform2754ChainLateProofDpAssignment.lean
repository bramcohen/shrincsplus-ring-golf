import Uniform2754ChainLateProofDpBoxCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000
variable (ok : ℕ → Node n j → Sample n j → Prop)
    (V : ℕ → Hist → ℚ) (t : ℕ) (b : Node n j)

theorem assignment_cover (early : t < j) (nn : ∀ t h, 0 ≤ V t h)
    (U : Finset (Sample n j)) (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (w v : ℚ) (nw : 0 ≤ w) (nv : 0 ≤ v) (kid : Sample n j → Node n j × ℚ)
    (hit : ∀ d ∈ U, advances k p ok t b d (kid d))
    (sub : ∀ d ∈ U, ∀ x y, inside (kid d).1.cell.target (kid d).1.cell.lane x y → inside X Y x y)
    (disj : ∀ d ∈ U, ∀ e ∈ U, ∀ x y,
      inside (kid d).1.cell.target (kid d).1.cell.lane x y →
      inside (kid e).1.cell.target (kid e).1.cell.lane x y → kid d = kid e)
    (cost : ∀ d ∈ U, (kid d).2 * V (t+1) (kid d).1.history ≤ w * v) :
    coversDay k p ok V t b U (boxMass X Y * (w * v)) := by
  let : DecidableEq (Node n j × ℚ) := Classical.typeDecidableEq _
  refine box_cover k p ok V t b early nn U X Y w v nw nv (U.image kid)
    (fun d m => ⟨_,mem_image_of_mem kid m,hit d m⟩) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨d,m,rfl⟩ := mem_image.mp hc
    exact (hit d m).1
  · intro c hc
    obtain ⟨d,m,rfl⟩ := mem_image.mp hc
    exact sub d m
  · intro x y c hc h f hf g
    obtain ⟨d,md,rfl⟩ := mem_image.mp hc
    obtain ⟨e,me,rfl⟩ := mem_image.mp hf
    exact disj d md e me x y h g
  · intro c hc
    obtain ⟨d,m,rfl⟩ := mem_image.mp hc
    exact cost d m

#print axioms assignment_cover
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
