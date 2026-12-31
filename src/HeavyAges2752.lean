import Uniform2754ChainOrderedProofCensus
import Uniform2754HighSourceTop

/-! Readiness for a released lane. The d = 0 disjunct in
canJoin and lateReady is excluded using generated histories. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def oldEnd (j : ℕ) := j - j%4 - if j%4 < 2 then 12 else 8

theorem old_lag {j r s : ℕ} (lo : 36 ≤ j) (hi : j < 44)
    (hs : s = if j < 40 then 40 else 44) (old : r ≤ oldEnd j) :
    11 ≤ j+1-r ∧ 11 ≤ s-r ∧ r ≤ 33 := by
  unfold oldEnd at old
  split at hs <;> split at old <;> omega

theorem dated_old {j r : ℕ} (d : ℤ) (lo : 36 ≤ j) (hi : j < 44)
    (old : r ≤ oldEnd j) : dated (j+1) r d ≤ 1 := by
  have a := (old_lag lo hi rfl old).1
  unfold dated
  rw [Nat.sub_eq_zero_of_le a,pow_zero]
  exact min_le_right _ _

theorem dated_bound (j r : ℕ) (d : ℤ) : dated (j+1) r d ≤ 8 := by
  refine (min_le_left _ _).trans ?_
  simp only [baseFee,priorFee]
  split_ifs <;> decide

theorem guard_bound (r : ℕ) : guardUnits r ≤ 16 := by
  unfold guardUnits
  have h : 11 - max 7 (44-r) ≤ 4 := by omega
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) h).trans (by norm_num)

theorem guard_old {r : ℕ} (hr : r ≤ 33) : guardUnits r = 1 := by
  unfold guardUnits
  rw [show 11 - max 7 (44-r) = 0 by omega,pow_zero]

theorem scale_one (k : Fin 3) (j : ℕ) (lo : 36 ≤ j) (hi : j < 44) :
    degreeScale k.val (j+1) = 1 := by
  have all : ∀ a : Fin 3, ∀ t : Fin 8, degreeScale a.val (t.val + 37) = 1 := by
    decide +kernel
  simpa only [show j-36+37 = j+1 by omega] using all k ⟨j-36,by omega⟩

variable {n j : ℕ} {k : Fin 3} {x : Ticket} {v : Population k n j x} {b y : Bucket n}

theorem release_nonzero (gen : generated v b) (hit : Reentry.Uniform2754.HighSource.history v.H y)
    (i : Fin n) (hi : i ∈ v.R) : v.d i ≠ 0 := by
  obtain ⟨_,_,r,d⟩ := Census.classifyOne gen hit i
  have ne := r.mp hi
  intro eq
  apply ne
  rw [← d,eq]
  rfl

theorem ready_age (gen : generated v b) (hit : Reentry.Uniform2754.HighSource.history v.H y)
    (i : Fin n) (hi : i ∈ v.R) (s : ℕ)
    (ready : v.d i = 0 ∨ 2049 < (1+(v.d i).natAbs)*2^(s-v.r i)) :
    9 ≤ s-v.r i := by
  have large := ready.resolve_left (release_nonzero gen hit i hi)
  have bounds := v.valid i hi
  by_contra low
  have p : (2:ℕ)^(s-v.r i) ≤ 2^8 := Nat.pow_le_pow_right (by decide) (by omega)
  have h := Nat.mul_le_mul (show 1+(v.d i).natAbs ≤ 5 by omega) p
  omega

#print axioms old_lag
#print axioms dated_old
#print axioms dated_bound
#print axioms guard_bound
#print axioms guard_old
#print axioms scale_one
#print axioms release_nonzero
#print axioms ready_age
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
