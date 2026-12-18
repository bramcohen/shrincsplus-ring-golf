import Uniform2754ChainCompactFullBatch
namespace Uniform2754.ChainCompact.Full.Clip
open Finset Selection End
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

theorem sum_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ range (n+1), f i :=
  End.maprange _ _

theorem cut (n m : ℕ) (f : ℕ → ℕ) (h : ∀ i, m < i → f i = 0) :
    sumN n f = sumN (min n m) f := by
  rw [sum_eq,sum_eq]
  symm
  apply sum_subset (range_mono (by omega))
  intro i _ h'
  simp only [mem_range] at *
  apply h
  omega

theorem split_sum (n : ℕ) (f g v : ℕ → ℕ) (e : ∀ i, f i = g i + v i) :
    sumN n f = sumN n g + sumN n v := by
  simp only [sum_eq,e,sum_add_distrib]

def short (p d h N n w cap : ℕ) (v : ℕ → ℕ) :=
  sumN (min w cap) fun a => sumN (min (n-w) (cap-a)) fun b =>
    w.choose a * h^a * (n-w).choose b * p^b * d^(N-b) * v (a+b)

theorem short_eq (p d h N n w cap : ℕ) (v : ℕ → ℕ) (e : ∀ m, cap < m → v m = 0) :
    pick p d h N n w v = short p d h N n w cap v := by
  unfold pick short
  rw [cut w cap]
  · apply congrArg (sumN _)
    funext a
    exact cut _ _ _ (fun b hb => by simp only [e (a+b) (by omega),mul_zero])
  · intro a ha
    have z (b : ℕ) := e (a+b) (by omega)
    simp only [sum_eq,z,mul_zero,sum_const_zero]

theorem split_pick (p d h N n w : ℕ) (f g v : ℕ → ℕ)
    (e : ∀ i, f i = g i + v i) :
    pick p d h N n w f = pick p d h N n w g + pick p d h N n w v := by
  unfold pick
  apply split_sum
  intro a
  apply split_sum
  intro b
  rw [e,mul_add]

def part (c : Rates) (w : ℕ) (v : ℕ → ℕ → ℕ) :=
  sumN c.h fun l => c.h.choose l * pick c.p c.d 2 c.N c.n w (v l)

def clipped (c : Rates) (w cap : ℕ) (v : ℕ → ℕ → ℕ) :=
  sumN (min c.h cap) fun l => c.h.choose l * short c.p c.d 2 c.N c.n w (cap-l) (v l)

theorem clipped_eq (c : Rates) (w cap : ℕ) (v : ℕ → ℕ → ℕ)
    (e : ∀ l t, cap < t+l → v l t = 0) :
    part c w v = clipped c w cap v := by
  unfold part clipped
  rw [cut c.h cap]
  · apply congrArg (sumN _)
    funext l
    rw [short_eq _ _ _ _ _ _ (cap-l) _ (fun t h => e l t (by omega))]
  · intro l hl
    have zero (t : ℕ) := e l t (by omega)
    simp only [pick,sum_eq,zero,mul_zero,sum_const_zero]

theorem split_part (c : Rates) (w : ℕ) (f g v : ℕ → ℕ → ℕ)
    (e : ∀ l t, f l t = g l t + v l t) :
    part c w f = part c w g + part c w v := by
  unfold part
  apply split_sum
  intro l
  rw [split_pick _ _ _ _ _ _ _ _ _ (e l),mul_add]

#print axioms clipped_eq
end Uniform2754.ChainCompact.Full.Clip
