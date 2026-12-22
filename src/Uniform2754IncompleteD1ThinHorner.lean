import Uniform2754IncompleteD1ThinColumn

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below weightedLaneSum)

/-- Evaluate all rows in one pass, using a shift and two additions per source. -/
def thinHorner (w n : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, x =>
    let y := thinHorner w n k (fun i => x (i+1))
    x 0 % 2^(n*w) + (y + (y <<< (n*w)))

theorem hornerColumns (w n k : ℕ) (x : ℕ → ℕ) :
    thinHorner w n k x = ∑ i ∈ range k, thinColumn w n i (x i) := by
  induction k generalizing x with
  | zero => simp [thinHorner]
  | succ k ih =>
    rw [thinHorner,ih,sum_range_succ']
    simp only [thinColumn,pow_zero,one_mul,Nat.shiftLeft_eq,pow_succ]
    rw [Nat.add_comm (∑ i ∈ range k, (2^(n*w)+1)^i * (x (i+1) % 2^(n*w))) (_ * _),←Nat.mul_succ, Nat.succ_eq_add_one, sum_mul, Nat.add_comm]
    apply congrArg (· + _)
    exact sum_congr rfl fun i _ => by ac_rfl

theorem thinHornerRead {w n k b : ℕ} {x : ℕ → ℕ} (pad : k+b+1 ≤ w)
    (src : ∀ i < k, Below w (2^b) (x i)) :
    Below w (2^(k+b+1)) (thinHorner w n k x) ∧
    ∀ j d : ℕ, d < n → digit w (j*n+d) (thinHorner w n k x) =
      ∑ i ∈ range k, i.choose j * digit w d (x i) := by
  have cap (d : ℕ) :
      (∑ i ∈ range k, digit w d (thinColumn w n i (x i))) < 2^(k+b+1) := by
    apply lt_of_le_of_lt (sum_le_sum (g:=fun i => 2^(i+b+1)) fun i hi =>
      ((thinRead (n:=n) (by have := mem_range.mp hi; omega) (src i (mem_range.mp hi))).1 d).le)
    clear src pad
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,show k+1+b+1 = k+b+1+1 by omega,pow_succ _ (k+b+1)]
      omega
  have read (d : ℕ) : digit w d (thinHorner w n k x) =
      ∑ i ∈ range k, digit w d (thinColumn w n i (x i)) := by
    rw [hornerColumns]
    simpa only [one_mul] using weightedLaneSum (range k) (fun _ => 1)
      (fun i => thinColumn w n i (x i)) w
      (fun i => by simp only [one_mul]; exact (cap i).trans_le (Nat.pow_le_pow_right (by decide) pad)) d
  refine ⟨fun d => by rw [read]; exact cap d,?_⟩
  intro j d hd
  rw [read]
  exact sum_congr rfl fun i hi =>
    (thinRead (by have := mem_range.mp hi; omega) (src i (mem_range.mp hi))).2 j d hd

#print axioms thinHornerRead
end Uniform2754.D1.Fresh
