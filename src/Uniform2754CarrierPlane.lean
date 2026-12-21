import Uniform2754CarrierSecondMenu

/-! Pack all day-28 columns at fixed load and split. At a fixed inner
base B the outer convolution pairs every old count x with every fresh
displacement v exactly once, in column b = x + v. -/
namespace Uniform2754.CarrierDerivative.SecondMenu
open Polynomial Finset IncompleteKronecker
noncomputable section
set_option maxHeartbeats 1200000

def axis (N : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range N, monomial i (f i)

theorem axis_coeff {N j : ℕ} (f : ℕ → ℕ) (hj : j < N) :
    (axis N f).coeff j = f j := by
  rw [axis,finsetSum_coeff,sum_eq_single_of_mem j (mem_range.mpr hj)]
  · simp
  · intro i _ hi
    simp [coeff_monomial,hi]

def plane (H N B : ℕ) : List SecondMenu → ℕ[X]
  | [] => 0
  | r::rs => axis N (fun v => r.menu.run v (B*512)) * axis N (r.base H B) + plane H N B rs

theorem plane_coeff (H N B b : ℕ) (rs : List SecondMenu) (hb : b < N) :
    (plane H N B rs).coeff b = run H B b rs := by
  induction rs with
  | nil => simp [plane,run]
  | cons r rs ih =>
    rw [plane,coeff_add,ih,run,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    unfold value
    rw [total_eq]
    refine congrArg (· + _) (sum_congr rfl fun v hv => ?_)
    rw [mem_range] at hv
    rw [axis_coeff _ (by omega),axis_coeff _ (by omega),mul_comm]

def stretch (N X : ℕ) (f : ℕ → ℕ) := total (fun i => f i * X^i) N

theorem axis_eval (N x : ℕ) (f : ℕ → ℕ) : (axis N f).eval x = stretch N x f := by
  simp only [axis,eval_finsetSum,eval_monomial,stretch,total_eq]

def compute (H N B x : ℕ) : List SecondMenu → ℕ
  | [] => 0
  | r::rs => stretch N x (fun v => r.menu.run v (B*512)) *
      stretch N x (r.base H B) + compute H N B x rs

theorem plane_eval (H N B x : ℕ) (rs : List SecondMenu) :
    (plane H N B rs).eval x = compute H N B x rs := by
  induction rs with
  | nil => simp [plane,compute]
  | cons r rs ih => rw [plane,eval_add,eval_mul,axis_eval,axis_eval,ih,compute]

theorem unpack {H N B L b : ℕ} (rs : List SecondMenu) (hb : b < N)
    (outer : compute H N B 1 rs < B^L) :
    compute H N B (B^L) rs / (B^L)^b % (B^L) = run H B b rs := by
  rw [← plane_eval] at outer ⊢
  rw [kron_decode _ _ outer,plane_coeff _ _ _ _ _ hb]

theorem plane_bound {H N B L b n : ℕ} (rs : List SecondMenu) (q : ℕ → ℕ)
    (hb : b < N) (inner : compute H N 1 1 rs < B)
    (outer : compute H N B 1 rs < B^L)
    (paid : columnCheck H B n (compute H N B (B^L) rs / (B^L)^b % (B^L)) q = true)
    (y : ℕ) (hy : y < n) (le : y ≤ H) : cost H b y rs ≤ q y := by
  rw [unpack rs hb outer] at paid
  apply bound rs q _ paid y hy le
  rw [← plane_eval] at inner
  rw [← plane_coeff H N 1 b rs hb]
  exact lt_of_le_of_lt (coeff_le_eval_one _ _) inner

#print axioms plane_bound
end
end Uniform2754.CarrierDerivative.SecondMenu
