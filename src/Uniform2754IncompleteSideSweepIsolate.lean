import Uniform2754IncompleteSideSweepDot
import Uniform2754IncompleteSidePlaneRound
namespace Uniform2754.SideEval.Wide
open Finset Alias29.Radix
set_option maxHeartbeats 1800000
variable {w n t k : ℕ} {f g : ℕ → ℕ}

theorem vecBound (hf : ∀ i < n, f i < 2^w) : vec w n f < 2^(n*w) := by
  induction n generalizing f with
  | zero => simp [vec,encode]
  | succ n ih =>
    have le := ih (f := fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    rw [head,Nat.succ_mul,pow_add,mul_comm (2^(n*w))]
    exact (Nat.add_lt_add_left (hf 0 (by omega)) _).trans_le
      (by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ le)

theorem groupVec (w n t : ℕ) (f : ℕ → ℕ) :
    vec w (n*t) f = vec (t*w) n (fun d => vec w t (fun k => f (d*t+k))) := by
  unfold vec encode
  rw [grouping]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [←pow_mul,←pow_mul,←pow_mul,mul_assoc,←pow_add]
  rw [show w*(d*t+i) = w*i+t*w*d by ring]

theorem isolateEq (hw : 0 < w) (hk : k < t) (hf : ∀ i < n*t, f i < 2^w) :
    isolate w t n k (vec w (n*t) f) = vec (t*w) n (fun d => f (d*t+k)) := by
  have size : w+k*w ≤ t*w := by
    rw [add_comm,←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hk
  have small (d : ℕ) (hd : d < n) (a : ℕ) (ha : a < t) : f (d*t+a) < 2^w := by
    have h := Nat.mul_le_mul_right t (show d+1 ≤ n from hd)
    rw [Nat.succ_mul] at h
    exact hf _ (by omega)
  rw [isolate,groupVec,windowShift (by omega) size (fun d hd => vecBound (small d hd))]
  apply same
  intro d hd
  have e := digitAt w (vec w t (fun i => f (d*t+i))) k
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod] at e
  rw [e]
  exact extract _ (by positivity) _ _ (small d hd) _ hk

theorem pairedTotalEq (hw : 0 < w) (hk : k < t) (hn : 0 < n)
    (hf : ∀ i < n*t, f i < 2^w) (hg : ∀ i < n*t, g i < 2^w)
    (lim : ∀ i < n, ∀ j < n, n*n*(f (i*t+k)*g (j*t+k)) < 2^(t*w)) :
    pairedTotal w t n k (vec w (n*t) f) (vec w (n*t) g) =
      ∑ i ∈ range n, f (i*t+k)*g ((n-1-i)*t+k) := by
  rw [pairedTotal,isolateEq hw hk hf,isolateEq hw hk hg]
  exact coeff (t*w) n (fun i => f (i*t+k)) (fun i => g (i*t+k)) hn lim

#print axioms pairedTotalEq
end Uniform2754.SideEval.Wide
