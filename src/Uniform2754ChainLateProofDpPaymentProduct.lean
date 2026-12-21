import Uniform2754ChainLateProofDpPayments
import Uniform2754ChainLateProofDpClosing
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

def paymentAt (x : Ticket) (y : Bucket n) (z : Trace n j) (A : ℕ → Finset (Fin n)) (t : ℕ) :=
  dayWeight k x y z t * closeCost j A t

theorem trace_product (x : Ticket) (y : Bucket n) (z : Trace n j) (hj : j < 44) :
    tracePayment k p x y z =
      ∑ A ∈ maskSet k p x y z, ∏ t ∈ range (j+1), paymentAt k x y z A t := by
  apply sum_congr rfl
  intro A _
  unfold paymentAt
  rw [prod_mul_distrib,close_product A hj]
  rfl

local instance paidDecidable : DecidableEq (ℕ → Finset (Fin n)) := Classical.typeDecidableEq _

theorem paid_witness {x : Ticket} {y : Bucket n} {z : Trace n j}
    {A : ℕ → Finset (Fin n)} (paid : A ∈ maskSet k p x y z) :
    ∃ u a, witnesses k p x y z A u a := by
  obtain ⟨e,m,rfl⟩ := mem_image.mp paid
  obtain ⟨u,a,h,_⟩ := mask_witness m
  exact ⟨u,a,h⟩

#print axioms trace_product
#print axioms paid_witness
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
