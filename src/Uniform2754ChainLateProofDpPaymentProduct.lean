import Uniform2754ChainLateProofDpDebit
import Uniform2754ChainLateProofTraceCover
import Uniform2754ChainLateProofDpClosing
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)

def dayWeight (x : Ticket) (y : Bucket n) (z : Trace n j) (t : ℕ) :=
  daily k x y z t / ∏ i, debitAt k x y z t i

def tracePayment (x : Ticket) (y : Bucket n) (z : Trace n j) :=
  ∑ A ∈ maskSet k p x y z, (∏ t ∈ range (j+1), dayWeight k x y z t) * rankPrice j A

def payments (j : ℕ) (x : Ticket) (y : Bucket n) :=
  ∑ z : Trace n j, tracePayment k p x y z

theorem payments_le (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) :
    (∑ z : Trace n j, avg (fun x => avg (fun y => cost k p x y z))) ≤
      avg (fun x => avg (fun y : Bucket n => payments k p j x y)) := by
  have inner (x : Ticket) :
      avg (fun y : Bucket n => payments k p j x y) =
        ∑ z : Trace n j, avg (fun y => tracePayment k p x y z) :=
    average_sum univ (fun z y => tracePayment k p x y z)
  simp_rw [inner]
  rw [average_sum univ (fun z x => avg (fun y => tracePayment k p x y z))]
  apply sum_le_sum
  intro z _
  apply avgMono
  intro x
  apply avgMono
  intro y
  unfold tracePayment dayWeight
  rw [←mul_sum]
  exact debit_cost k x y z hn long hj p

theorem mass_payments (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (hp : p ∈ grid n) :
    mass (book k hn hj) p ≤ Load.unitCap k *
      avg (fun x => avg (fun y : Bucket n => payments k p j x y)) :=
  (budget k p hn hj hp).trans
    (mul_le_mul_of_nonneg_left (payments_le k p hn long hj) (Load.capPos _))

#print axioms mass_payments
end Ranked
end StopCover
end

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
