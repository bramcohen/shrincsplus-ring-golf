import Uniform2754WarmReplayDigit
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
namespace Uniform2754.WarmReplayDigit

abbrev Plane := ℕ → ℕ → ℤ

def rankPack (B : ℤ) (c : ℕ) (K : Plane) : ℤ :=
  ∑ f ∈ range (29-c), ∑ i ∈ range (c+f+1), K f i * B^(i+29*f)

def inputPack (B : ℤ) (T : Plane) : ℤ :=
  ∑ r ∈ range 29, ∑ j ∈ range (29-r), T r j * B^(28-r+29*j)

def shiftPack (B : ℤ) (S : ℕ → ℤ) : ℤ :=
  ∑ g ∈ range 29, S g * B^(29*g)

def rankMass (c : ℕ) (K : Plane) : ℤ :=
  ∑ f ∈ range (29-c), ∑ i ∈ range (c+f+1), |K f i|

def inputMass (T : Plane) : ℤ :=
  ∑ r ∈ range 29, ∑ j ∈ range (29-r), |T r j|

def shiftMass (S : ℕ → ℤ) : ℤ := ∑ g ∈ range 29, |S g|

def dot (c h : ℕ) (K T : Plane) (S : ℕ → ℤ) : ℤ :=
  ∑ f ∈ range (h+1), ∑ i ∈ range (c+f+1),
    ∑ j ∈ range (h-f+1), (K f i * T i j) * S (h-f-j)

private theorem pick (s : ℕ → ℤ) (d h : ℕ) (hh : h ≤ 28) :
    (∑ g ∈ range 29, if d+g=h then s g else 0) =
      if d ≤ h then s (h-d) else 0 := by
  by_cases hd : d ≤ h
  · rw [if_pos hd,Finset.sum_eq_single_of_mem (h-d) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro g _ ne
      exact if_neg (by omega)
  · rw [if_neg hd]
    exact sum_eq_zero fun i _ => if_neg (by omega)

private theorem truncate (s : ℕ → ℤ) (n d h : ℕ) (hn : d ≤ h → h-d < n) :
    (∑ i ∈ range n, if d+i ≤ h then s i else 0) =
      if d ≤ h then ∑ i ∈ range (h-d+1), s i else 0 := by
  by_cases hd : d ≤ h
  · rw [if_pos hd,←Finset.sum_filter]
    have e : (range n).filter (fun i => d+i ≤ h) = range (h-d+1) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [e]
  · rw [if_neg hd]
    exact sum_eq_zero fun i _ => if_neg (by omega)

private theorem slot (K T : Plane) (S : ℕ → ℤ) (f i h : ℕ) (hi : i ≤ 28)
    (hh : h ≤ 28) (fit : f ≤ h → i + (h-f) ≤ 28) :
    (∑ r ∈ range 29, ∑ j ∈ range (29-r), ∑ g ∈ range 29,
      if i=r ∧ f+j+g=h then (K f i * T r j) * S g else 0) =
    if f ≤ h then ∑ j ∈ range (h-f+1), (K f i * T i j) * S (h-f-j) else 0 := by
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · simp only [true_and]
    simp_rw [pick (fun g => K f i * T i _ * S g) _ _ hh]
    simp only [Nat.sub_add_eq]
    exact truncate (fun j => K f i * T i j * S (h-f-j)) _ f h (by omega)
  · intro r _ ne
    simp [Ne.symm ne]

private theorem central (K T : Plane) (S : ℕ → ℤ) (c h : ℕ) (hc : c+h ≤ 28) :
    (∑ f ∈ range (29-c), ∑ i ∈ range (c+f+1),
      ∑ r ∈ range 29, ∑ j ∈ range (29-r), ∑ g ∈ range 29,
      if i=r ∧ f+j+g=h then (K f i * T r j) * S g else 0) = dot c h K T S := by
  unfold dot
  have z := truncate (fun f => ∑ i ∈ range (c+f+1),
    ∑ j ∈ range (h-f+1), (K f i * T i j) * S (h-f-j)) (29-c) 0 h (by omega)
  simp only [zero_add,Nat.sub_zero,Nat.zero_le,if_true] at z
  rw [←z]
  refine sum_congr rfl fun f hf => ?_
  rw [mem_range] at hf
  by_cases ok : f ≤ h
  · rw [if_pos ok]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [slot K T S f i h (by omega) (by omega) (by omega),if_pos ok]
  · rw [if_neg ok]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [slot K T S f i h (by omega) (by omega) (by omega),if_neg ok]

/-- Multiplying the three integer series isolates the diagonal of the
rank and input indices, summed over all three degree splits. -/
theorem packed (B : ℤ) (hB : 1 ≤ B) (K T : Plane) (S : ℕ → ℤ)
    (c h : ℕ) (hc : c+h ≤ 28) :
    At B (28+29*h) (rankPack B c K * inputPack B T * shiftPack B S)
      (dot c h K T S) (rankMass c K * inputMass T * shiftMass S) := by
  rw [←central K T S c h hc]
  unfold rankPack inputPack rankMass inputMass
  simp only [sum_mul]
  simp only [mul_sum]
  simp only [sum_mul]
  unfold shiftPack shiftMass
  simp only [mul_sum]
  have hb : 0 ≤ B := by omega
  refine At.sum _ _ _ _ hb fun f hf => ?_
  refine At.sum _ _ _ _ hb fun i hi => ?_
  refine At.sum _ _ _ _ hb fun r hr => ?_
  refine At.sum _ _ _ _ hb fun j _ => ?_
  refine At.sum _ _ _ _ hb fun g _ => ?_
  rw [mem_range] at hf hi hr
  have e := product hB (K f i) (T r j * S g) i r f (j+g) h (by omega) (by omega)
  rw [abs_mul (T r j),←mul_assoc (K f i) (T r j),←add_assoc f j g,
    ←mul_assoc |K f i|] at e
  rw [mul_assoc, mul_mul_mul_comm (T r j),←pow_add,show 28-r+29*j+29*g = 28-r+29*(j+g) by omega]
  exact e

#print axioms packed
end Uniform2754.WarmReplayDigit
