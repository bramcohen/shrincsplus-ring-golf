import SignLogCapLowerTrail2752
import SignLogCapLowerSpatial2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Signer.Scan.Attached (Layer lower)
open Signer.Scan.Attached.Route (row depth)
open Uniform2752.Digest (Place)
open LowerFrames (count)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def route (p : Place) (l : Layer) := Lower.route (lower l) (row p l)
def indexAt (p : Place) (l : Layer) (n : ℕ) :=
  2^(depth p l - n) + route p l / 2^(n+1)

theorem route_limits (p : Place) (l : Layer) :
    depth p l ≤ 9 ∧ route p l < 2^(depth p l+1) ∧ indexAt p l 0 < count l / 2 := by
  cases l
  · change 8 ≤ 9 ∧ p.2.2.1.val < 512 ∧ 256 + p.2.2.1.val / 2 < 512
    have h : p.2.2.1.val < 512 := p.2.2.1.isLt
    omega
  · have h : p.2.1.val < 992 := p.2.1.isLt
    change (if p.2.1.val < 960 then 9 else 8) ≤ 9 ∧
      (if p.2.1.val < 960 then p.2.1.val else p.2.1.val-480) <
        2^((if p.2.1.val < 960 then 9 else 8)+1) ∧
      2^(if p.2.1.val < 960 then 9 else 8) +
        (if p.2.1.val < 960 then p.2.1.val else p.2.1.val-480) / 2 < 992
    split_ifs <;> norm_num <;> omega
  · change 8 ≤ 9 ∧ p.1.val < 512 ∧ 256 + p.1.val / 2 < 512
    have h : p.1.val < 512 := p.1.isLt
    omega

theorem index_root (p : Place) (l : Layer) : indexAt p l (depth p l) = 1 := by
  rw [indexAt,Nat.sub_self,pow_zero,Nat.div_eq_of_lt (route_limits p l).2.1]

theorem index_step (p : Place) (l : Layer) {n : ℕ} (le : n+1 ≤ depth p l) :
    indexAt p l n = 2*indexAt p l (n+1) + (route p l / 2^(n+1))%2 := by
  rw [indexAt,indexAt,show depth p l - n = depth p l - (n+1) + 1 by omega,
    pow_succ,pow_succ 2 (n+1),← Nat.div_div_eq_div_mul]
  omega

theorem index_range (p : Place) (l : Layer) {n : ℕ} (le : n ≤ depth p l) :
    1 ≤ indexAt p l n ∧ indexAt p l n < count l / 2 := by
  constructor
  · unfold indexAt
    have : 0 < 2^(depth p l - n) := by positivity
    exact Nat.le_trans this (Nat.le_add_right _ _)
  · induction n with
    | zero => exact (route_limits p l).2.2
    | succ k ih =>
      have h := ih (by omega)
      rw [index_step p l le] at h
      omega

#print axioms route_limits
#print axioms index_root
#print axioms index_step
#print axioms index_range
end Alias29.U2752.LogHeap.Meter
