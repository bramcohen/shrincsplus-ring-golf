import Uniform2754ChainWarmProofPacked
import Uniform2754ChainBinsPolynomial
import Uniform2754ChainRimWarmShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
open _root_.Uniform2754.Small.Packed (limb)

variable {ι : Type}

def vec (R n : ℕ) (v : ℕ → ℕ) := ∑ j ∈ range n,v j * R^j

def batch (R n : ℕ) (I : Finset ι) (weight : ι → ℕ) (v : ι → ℕ → ℕ) :=
  ∑ i ∈ I, weight i * vec R n (v i)

theorem unpack {R n : ℕ} (I : Finset ι) (weight : ι → ℕ) (v : ι → ℕ → ℕ)
    (h : batch 1 n I weight v < R) (j : ℕ) (hj : j<n) :
    limb R (batch R n I weight v) j = ∑ i ∈ I,weight i * v i j := by
  have E : batch R n I weight v = vec R n (fun j => ∑ i ∈ I,weight i * v i j) := by
    simp only [batch,vec,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [E,limb,←_root_.Alias29.Radix.field]
  refine _root_.Alias29.Radix.extract R (by omega) n _ ?_ j hj
  intro k hk
  refine lt_of_le_of_lt (sum_le_sum ?_) h
  intro i _
  apply Nat.mul_le_mul_left
  simpa only [vec,one_pow,mul_one] using
    (single_le_sum (f:=v i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk))

def readBatch (R n data d : ℕ) (f : ℕ → ℚ) :=
  (∑ j ∈ range n,(limb R data j:ℚ) * f j) / (d:ℚ)

theorem batchExact {R n : ℕ} (I : Finset ι) (w : ι → ℕ) (v : ι → ℕ → ℕ)
    (h : batch 1 n I w v < R) (d u : ℕ) (f : ℕ → ℚ) :
    readBatch R n (batch R n I w v) (d*u) f =
      ∑ i ∈ I, (w i:ℚ)/d * ∑ j ∈ range n,(v i j:ℚ)/u*f j := by
  unfold readBatch
  rw [Nat.cast_mul,Finset.sum_div]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [unpack I w v h j (mem_range.mp hj),Nat.cast_sum,sum_mul,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def price (P : Shelf) (unit u p : ℕ) (x : Key) (z : Bool) (j : ℕ) :=
  if z ∧ j=x.live+x.arrivals then 0 else
    splitPrice (P u (index p) 0) (P u (index p) 2) (decide (x.late=0))
      (index p).val unit (x.live+x.arrivals) (x.arrivals-x.late) x.late j (maskSlot ∅) z

theorem priceEq (P : Shelf) (unit u p : ℕ) (x : Key) (z : Bool) (j : ℕ) :
    (price P unit u p x z j:ℚ)/unit =
    lanes P unit u (index p) ∅ x.live x.arrivals x.late j z := by
  unfold price lanes
  split <;> simp

def keyMass (I : Finset Key) (w : Key → ℕ) (d : ℕ) : SumAt Slot :=
  fun f => ∑ x ∈ I, (w x:ℚ)/d * f (.inl x)

def keyPrice (P : Shelf) (unit u p : ℕ) (z : Bool) (x : Key) := price P unit u p x z

def bucket (x : Key) : Key := { x with live := x.live+x.arrivals, arrivals := 0, late := 0 }

theorem bucketNext (x : Key) (j z : ℕ) : (bucket x).next j z = x.next j z := by
  simp [Key.next,bucket]

theorem rankBatch {R : ℕ} (P : Shelf) (unit u p k q : ℕ) (K : PolicyRow) (I : Finset Key)
    (w : Key → ℕ) (d : ℕ) (b : Key) (same : ∀ x ∈ I,bucket x = b)
    (fit : ∀ z,batch 1 (b.live+1) I w (keyPrice P unit u p z) < R) (f : Row → ℚ) :
    rank k q (lanes P unit u) K p (keyMass I w d) f =
    readBatch R (b.live+1) (batch R (b.live+1) I w (keyPrice P unit u p false)) (d*unit)
      (fun j => f (chooseRow K p (b.next j 0))) +
    readBatch R (b.live+1) (batch R (b.live+1) I w (keyPrice P unit u p true)) (d*unit)
      (fun j => f (chooseRow K p (b.next j 1))) := by
  rw [batchExact _ _ _ (fit false),batchExact _ _ _ (fit true),←sum_add_distrib]
  unfold rank keyMass
  apply sum_congr rfl
  intro x hx
  rw [←same x hx]
  simp only [bucketNext,keyPrice,priceEq,←mul_add,←sum_add_distrib]
  rfl

#print axioms rankBatch
