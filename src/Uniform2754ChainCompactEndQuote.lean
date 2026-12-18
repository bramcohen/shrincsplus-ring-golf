import Uniform2754ChainCompactMixQuote
import Uniform2754ChainCompactEndBlend
namespace Uniform2754.ChainCompact.End
open Finset Uniform2754.Small
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

def width (n : ℕ) (hi : Bool) := if hi then n else 0
def rate (hi : Bool) : ℕ := if hi then 2 else 1

def sumN (n : ℕ) (f : ℕ → ℕ) := ((List.range (n+1)).map f).sum

theorem castSum (n : ℕ) (f : ℕ → ℕ) :
    (sumN n f:ℚ) = ∑ i ∈ range (n+1), (f i : ℚ) := by
  unfold sumN
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Nat.cast_add,ih,sum_range_succ (n:=n+1)]
    simp

def combined (n h : ℕ) (hi : Bool) (p : ℕ → ℕ → ℕ) :=
  sumN h fun l => h.choose l * sumN n fun t => n.choose t * rate hi ^ t * p l t

theorem selected_eq_sum (n : ℕ) (hi : Bool) (f : ℕ → ℚ) :
    selected 1 2 n (width n hi) f =
      ∑ t ∈ range (n+1), (n.choose t:ℚ) * (rate hi:ℚ)^t * f t := by
  cases hi <;> simp [width,selected,rate,coeff]

theorem combined_eq (n h D : ℕ) (hi : Bool) (p : ℕ → ℕ → ℕ) :
    (combined n h hi p:ℚ) / D =
      ∑ l ∈ range (h+1), (h.choose l:ℚ) *
        selected 1 2 n (width n hi) (Mix.unitPrice D p l) := by
  rw [combined,castSum,sum_div]
  apply sum_congr rfl
  intro l _
  rw [Nat.cast_mul,castSum,selected_eq_sum, mul_div_assoc, sum_div]
  congr 1
  apply sum_congr rfl
  intro t _
  simp [Mix.unitPrice,mul_div_assoc]

/-- Preserve the signed singleton correction by moving its negative term
to the other side before checking the natural-number comparison. -/
def test (n h A : ℕ) (hi : Bool) (p : ℕ → ℕ → ℕ) (W target : ℕ) : Bool :=
  decide (combined n h hi p + width n hi * W ≤ A * target + width n hi * 2 * p 0 1)

theorem endpoint (n h A S N : ℕ) (hi : Bool) (p : ℕ → ℕ → ℕ) (W target : ℕ)
    (ha : 0 < A) (hs : 0 < S) (ok : test n h A hi p W target = true) :
    quote n h N 1 (Mix.single (A*S) p W) (Mix.unitPrice (A*S) p)
      (fun _ => 0) (width n hi) ≤ (target:ℚ)/S := by
  have e := of_decide_eq_true (show decide (combined n h hi p + width n hi*W ≤
    A*target + width n hi*2*p 0 1) = true from ok)
  have ce : (combined n h hi p:ℚ) + (width n hi:ℚ)*W ≤
      (A:ℚ)*target + (width n hi:ℚ)*2*p 0 1 := by exact_mod_cast e
  have zero : selected 1 4 N (h+width n hi) (fun _ => 0) = 0 := by simp [selected]
  rw [quote,row,zero,zero_add,←combined_eq,zero_add]
  unfold Mix.single Mix.unitPrice
  push_cast
  field_simp
  linarith only [ce]

theorem interpolate (n h A S N w : ℕ) (p : ℕ → ℕ → ℕ) (W low high : ℕ)
    (fit : h+n ≤ N) (hw : w ≤ n) (ha : 0 < A) (hs : 0 < S)
    (lo : test n h A false p W low = true) (up : test n h A true p W high = true) :
    quote n h N 1 (Mix.single (A*S) p W) (Mix.unitPrice (A*S) p) (fun _ => 0) w ≤
      blend n w ((low:ℚ)/S) ((high:ℚ)/S) := by
  have nonneg : ∀ l t, 0 ≤ Mix.unitPrice (A*S) p l t := by
    intro l t; unfold Mix.unitPrice; positivity
  exact blend_chord (quote_convex fit (by norm_num) (fun _ => le_rfl) nonneg)
    hw le_rfl (endpoint n h A S N false p W low ha hs lo)
    (endpoint n h A S N true p W high ha hs up)
#print axioms interpolate
end Uniform2754.ChainCompact.End
