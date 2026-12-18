import Uniform2754OrdinaryHistoryProbeSignedOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

variable {I : Type} (A : Finset I) (v : I → ℚ)
def merge (p : I → X → ℚ) (x : X) := ∑ i ∈ A,v i * p i x
theorem mergeMass (p : I → X → ℚ) :
    (∑ x,merge A v p x) = ∑ i ∈ A,v i * ∑ x,p i x := by
  simp only [merge,mul_sum]
  rw [sum_comm]

theorem mergeLift {p q : I → X → ℚ} (low : ∀ i ∈ A,0 ≤ v i)
    (e : ∀ i ∈ A,Lift d (p i) (q i)) :
    Lift d (merge A v p) (merge A v q) := by
  constructor
  · intro x
    exact sum_nonneg fun i hi => mul_nonneg (low i hi) ((e i hi).1 x)
  rw [mergeMass,mergeMass]
  exact ⟨sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (e i hi).2.1 (low i hi),
    fun x h => sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left ((e i hi).2.2 x h) (low i hi)⟩

variable [DecidableEq X]

theorem mergeAdjust (b : X → ℚ) (a : I → ℚ × ℚ) :
    merge A v (fun i => adjust d b (a i)) =
    adjust d b (∑ i ∈ A,v i*(a i).1,∑ i ∈ A,v i*(a i).2) := by
  funext x
  by_cases h : x=d <;> simp [merge,adjust,h,mul_add,sum_add_distrib,sum_mul,mul_assoc]

theorem mergeEval (p : I → X → ℚ) (L : List (X → ℚ)) (S : Finset B) :
    eval hit (merge A v p :: L) S = ∑ i ∈ A,v i * eval hit (p i :: L) S := by
  simp only [eval,merge,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
#print axioms mergeLift
#print axioms mergeAdjust
#print axioms mergeEval
end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
