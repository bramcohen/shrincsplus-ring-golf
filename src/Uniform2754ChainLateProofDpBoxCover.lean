import Uniform2754ChainLateProofDpDayCover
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

theorem box_cover (early : t < j) (nn : ∀ t h, 0 ≤ V t h)
    (U : Finset (Sample n j)) (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (w v : ℚ) (nw : 0 ≤ w) (nv : 0 ≤ v)
    (B : Finset (Node n j × ℚ))
    (hit : ∀ d ∈ U, ∃ e ∈ B, advances k p ok t b d e)
    (positive : ∀ e ∈ B, 0 ≤ e.2)
    (sub : ∀ e ∈ B, ∀ x y, inside e.1.cell.target e.1.cell.lane x y → inside X Y x y)
    (disj : ∀ x y, ∀ e ∈ B, inside e.1.cell.target e.1.cell.lane x y →
      ∀ f ∈ B, inside f.1.cell.target f.1.cell.lane x y → e = f)
    (cost : ∀ e ∈ B, e.2 * V (t+1) e.1.history ≤ w * v) :
    coversDay k p ok V t b U (boxMass X Y * (w * v)) := by
  refine ⟨B,fun e he => mul_nonneg (positive e he) (capacity_nn V _ _ nn),hit,?_⟩
  let value := fun e : Node n j × ℚ => e.2 * V (t+1) e.1.history
  have eq (e : Node n j × ℚ) : bill V t e =
      boxMass e.1.cell.target e.1.cell.lane * value e := by
    rw [bill,capacity,if_pos (show t+1 ≤ j from early)]
    unfold value
    ring
  simp_rw [eq]
  rw [←box_average X Y]
  refine disjoint_boxes B _ _ value _ ?nn disj ?cost
  case cost =>
    intro x y e he xy
    rw [if_pos (sub e he x y xy)]
    exact cost e he
  case nn =>
    intro x y
    split
    · exact mul_nonneg nw nv
    · exact le_rfl

#print axioms box_cover
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
