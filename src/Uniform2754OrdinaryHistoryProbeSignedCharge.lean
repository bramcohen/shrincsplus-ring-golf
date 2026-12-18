import Uniform2754OrdinaryHistoryProbeSignedMask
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

variable {X B : Type} [DecidableEq B] {R : Finset Point} {D : ℚ}
    {p : X → Path} {w : Path} {U : Finset X} {A : Bool → ℚ}
    {hit : Report R → Finset B} {M : ℚ} {n : ℕ}

def table (R : Finset Point) (D M b : ℚ) :=
  Signed.signed none (model R D) M (D*b)

theorem validLift (h : Law p w U A) (hd : 0<D)
    (front : ∀ s ∈ R,frontier w s.1.val s.2)
    (cap : A false ≤ M) :
    Signed.Lift none (frequency R p U) (table R D M (A true)) := by
  apply Signed.above none _ (modelMass R D) _ (modelCap h hd front)
  · intro x;unfold frequency;positivity
  rw [freqTotal]
  exact h.mass.trans cap

theorem Reach.good (r : Reach R hit) (hd : 0<D) (cover : R.card ≤ D)
    {b : ℚ} (low : 0 ≤ b) (reserve : (32+6*n)*b ≤ M) :
    Signed.Good hit none n (table R D M b) := by
  refine Signed.goodCap hit none r.dark (modelLow hd cover) (modelMass _ _)
    (mul_nonneg hd.le low) ?_
  intro S hs
  refine le_trans (mul_le_mul_of_nonneg_left (r.cost hd cover S) (mul_nonneg hd.le low)) ?_
  rw [←mul_div_assoc,mul_comm D, mul_right_comm, mul_div_cancel_right₀ _ hd.ne',mul_comm]
  refine le_trans ?_ reserve
  apply mul_le_mul_of_nonneg_right _ low
  gcongr

#print axioms validLift
#print axioms Reach.good
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
