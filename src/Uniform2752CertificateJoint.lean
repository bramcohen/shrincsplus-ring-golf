import Uniform2752InteriorPairBridge2752

/-! L.3 adapter for CertificateInputs2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Paths Batch Contacts.Sieve.Large
open Short2755.Primary.RootGame.Alias29.Reentry
open Ordinary2754.Triple.Repair.Lag.Physical
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

theorem certificate_joint
    -- L.3.2
    (data : ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
      ∃ (place : Bucket q → Ticket → Placement q) (menu : Finset Arc → ℕ),
        ∀ c ∈ cases selected k q,
          Nonempty (SourceCheck (physicalSource k q lo hi place menu) c fastJointKernel))
    -- L.3.4.1
    (pairBound_all_75 : PairBound fastJointKernel cs75) :
    2^20 * totalCost exactRows ≤ 2530580843 := by
  have bound := integrated data (exactSum_le_of_pairBound pairBound_all_75)
  exact (mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℚ) ≤ 2^20)).trans (by norm_num)

#print axioms certificate_joint
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
