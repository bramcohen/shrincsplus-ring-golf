import Uniform2754SmallDense
namespace Uniform2754.Small.Packed.Dense
open Finset Profile
set_option maxHeartbeats 1600000
def isum (f : ℕ → ℤ) : ℕ → ℤ
 | 0 => 0
 | i+1 => isum f i + f i

theorem isum_eq (f : ℕ → ℤ) (n : ℕ) : isum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum,ih,sum_range_succ]

abbrev Plane := ℕ → ℕ → ℕ
def evalPlane (L k m : ℕ) (p : Plane) :=
  isum (fun x => isum (fun y => isum (fun z => isum (fun w =>
    value k m (slot (p x y) (z*L+w))) L) L) L) L

def replay (s L : ℕ) (p : Plane) (k : ℕ) :=
  (List.range (9-k)).all fun m =>
    bounded (Series.low s k m) (k+m) &&
    decide (evalPlane L k m p = (lift (Series.low s k m) (k+m):ℤ))

theorem recover {s L k m : ℕ} {p : Plane} {f : ℕ → ℕ}
    (check : replay s L p k = true) (hk : k+m ≤ 8)
    (hf : ∀ i ≤ k+m, f i < R)
    (eq : (∑ i ∈ range (k+m+1), (f i:ℤ)*(R:ℤ)^i) = evalPlane L k m p)
    (i : ℕ) (hi : i ≤ k+m) : f i = Series.low s k m i := by
  simp only [replay,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at check
  have h := check m (by omega)
  exact Profile.unique hf h.1 (eq.trans h.2) i hi

#print axioms recover
end Uniform2754.Small.Packed.Dense
