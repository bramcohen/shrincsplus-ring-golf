import Uniform2754CarrierLoadShift
import Uniform2754CarrierShift

/-! Reindex a physical load slice with fixed incoming centers and a shared
menu by the two axes used by the checked integer convolution. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
namespace ShiftFiber
open Finset _root_.Uniform2754.CarrierPacked
noncomputable section
set_option maxHeartbeats 1800000

def uses (p : Census) (t : ℕ) :=
  ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
    if j+l=t then reuse p.b p.c p.d j l else 0

theorem collect (p : Census) (N : ℕ) (hn : p.b+p.c+p.d ≤ N) (f : ℕ → ℚ) :
    (∑ t ∈ range (N+1), uses p t * f t) =
    ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1), reuse p.b p.c p.d j l * f (j+l) := by
  simp only [uses,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  have mem : j+l ∈ range (N+1) := by simp only [mem_range] at *; omega
  rw [sum_eq_single_of_mem _ mem,if_pos rfl]
  intro t _ ne
  rw [if_neg (Ne.symm ne)]

def mass (A : Finset Census) (T : Table) (i t h : ℕ) :=
  ∑ p ∈ A, if p.load=i+h then T p * uses p t else 0

def bill (S : Step) (A Z : Finset Census) (T : Table) :=
  ∑ p ∈ A, T p * ∑ z ∈ Z, entry S p z / (z.centers.factorial : ℚ)

theorem factor (S : Step) (A Z : Finset Census) (T : Table) (i q N : ℕ)
    (slice : ∀ z, z ∈ Z ↔ z.load=i+q)
    (mem : ∀ p ∈ A, p ∈ S.source)
    (shape : ∀ p ∈ A, p.centers=i ∧ p.load ≤ i+q ∧ p.b+p.c+p.d ≤ N)
    (price : ℕ → ℕ → ℚ)
    (same : ∀ p ∈ A, ∀ t d, menuPrice S.last (S.menu p) p.centers t d = price t d) :
    bill S A Z T =
      ∑ t ∈ range (N+1), ∑ h ∈ range (q+1), mass A T i t h * price t (q-h) := by
  simp only [mass,sum_mul,ite_mul,zero_mul]
  conv_rhs =>
    enter [2,t]
    rw [sum_comm]
  rw [sum_comm (s := range (N+1))]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hc,hl,hn⟩ := shape p hp
  have low : i ≤ p.load := by unfold Census.load; omega
  have hm : p.load-i ∈ range (q+1) := by rw [mem_range]; omega
  have hz : ∀ z, z ∈ Z ↔ z.load=p.load+(q-(p.load-i)) := by
    intro z
    rw [slice,show p.load+(q-(p.load-i))=i+q by omega]
  unfold entry
  rw [shift_menu S.last (S.menu p) (S.valid p (mem p hp)) p _ Z hz]
  simp only [same p hp]
  rw [← collect p N hn (fun t => price t (q-(p.load-i))),mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single_of_mem _ hm,if_pos (by omega),mul_assoc]
  intro h _ ne
  rw [if_neg (by omega)]


theorem bounded (A : Finset Census) (T : Table) (i q N : ℕ)
    (price : ℕ → ℕ → ℚ) (P V : Bi) (a b : ℕ → ℚ) (scale : ℚ) (nn : 0 ≤ scale)
    (ab : ∀ t ≤ N, a t * b t = scale)
    (left : ∀ t ≤ N, ∀ h ≤ q,
      0 ≤ mass A T i t h ∧ mass A T i t h ≤ ((P.coeff t).coeff h : ℚ) * a t)
    (right : ∀ t ≤ N, ∀ d ≤ q, mass A T i t (q-d) ≠ 0 →
      0 ≤ price t d ∧ price t d ≤ ((V.coeff (N-t)).coeff d : ℚ) * b t) :
    (∑ t ∈ range (N+1), ∑ h ∈ range (q+1), mass A T i t h * price t (q-h)) ≤
      (_root_.Uniform2754.CarrierPacked.charge N q P V : ℚ) * scale := by
  simp only [_root_.Uniform2754.CarrierPacked.charge,Nat.cast_sum,Nat.cast_mul,sum_mul]
  refine sum_le_sum fun t ht => sum_le_sum fun h hh => ?_
  have ht' : t ≤ N := by simpa using ht
  obtain ⟨mx,px⟩ := left t ht' h (by simpa using hh)
  by_cases z : mass A T i t h = 0
  · rw [z,zero_mul]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) nn
  have eq : q-(q-h)=h := by simp only [mem_range] at hh; omega
  obtain ⟨my,py⟩ := right t ht' (q-h) (Nat.sub_le _ _) (by rwa [eq])
  rw [← ab t ht',mul_mul_mul_comm]
  exact mul_le_mul px py my (mx.trans px)

#print axioms bounded

#print axioms factor
end
end ShiftFiber
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
