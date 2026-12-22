import Uniform2754ChainOrderedProofNativeNarrow
import Uniform2754ChainPrefixProofTriangle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Polynomial

/-- One coefficient row, indexed by the number carried into the next block. -/
def encode (R h : ℕ) (v : ℕ → ℕ) := ∑ s ∈ range h, v s * R^s

def row (h : ℕ) (v : ℕ → ℕ) : ℕ[X] :=
  ∑ s ∈ range h, Polynomial.C (v s) * Polynomial.X^s

theorem rowAt (R h : ℕ) (v : ℕ → ℕ) :
    (row h v).eval R=encode R h v := by
  simp [encode,row,eval_finsetSum]

theorem rowCoeff (h : ℕ) (v : ℕ → ℕ) {s : ℕ} (hs : s<h) :
    (row h v).coeff s=v s := by
  simp [row,finsetSum_coeff,coeff_C_mul_X_pow,hs]

def weighted (d : ℕ) (w y : ℕ → ℕ) :=
  ∑ e ∈ range (d+1), if w e=0 then 0 else w e * y e

theorem weightedEq (d : ℕ) (w y : ℕ → ℕ) :
    weighted d w y=∑ e ∈ range (d+1), w e * y e := by
  unfold weighted
  refine sum_congr rfl fun e _ => ?_
  split
  · next h => simp [h]
  rfl

/-- One packed sum over all splits e+l=d, with carry detection and an exact fallback. -/
def vector (R h d : ℕ) (w : ℕ → ℕ) (v : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  if weighted d w (fun e => encode 1 h (v e)) < R then
    let z := weighted d w (fun e => encode R h (v e))
    fun s => z / R^s % R
  else fun s => weighted d w (fun e => v e s)

theorem vectorEq (R h d : ℕ) (w : ℕ → ℕ) (v : ℕ → ℕ → ℕ) {s : ℕ} (hs : s<h) :
    vector R h d w v s=∑ e ∈ range (d+1), w e * v e s := by
  unfold vector
  split
  · next z =>
    let Q : ℕ[X] := ∑ e ∈ range (d+1), C (w e) * row h (v e)
    have evalQ (B : ℕ) : Q.eval B=weighted d w (fun e => encode B h (v e)) := by
      simp [Q,eval_finsetSum,rowAt,weightedEq]
    have coeffQ : Q.coeff s=∑ e ∈ range (d+1), w e * v e s := by
      simp only [Q,finsetSum_coeff,coeff_C_mul,rowCoeff h _ hs]
    rw [←evalQ] at z
    dsimp only
    rw [←evalQ,Census.Packed.recover Q R s z,coeffQ]
  exact weightedEq ..

def fee (h d : ℕ) (w : ℕ → ℕ) (v : ℕ → ℕ → ℕ) (pay : ℕ → ℕ) :=
  let a := vector (2^768) h d w v
  ∑ s ∈ range h, if a s=0 then 0 else a s * pay s

theorem feeEq (h d : ℕ) (w : ℕ → ℕ) (v : ℕ → ℕ → ℕ) (pay : ℕ → ℕ) :
    fee h d w v pay=∑ e ∈ range (d+1), w e * ∑ s ∈ range h, v e s * pay s := by
  unfold fee
  simp only [mul_sum]
  rw [sum_comm (s:=range (d+1))]
  refine sum_congr rfl fun s hs => ?_
  rw [vectorEq _ _ _ _ _ (mem_range.mp hs)]
  simp only [←mul_assoc,←sum_mul]
  split
  · next h => rw [h,zero_mul]
  rfl
#print axioms feeEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
