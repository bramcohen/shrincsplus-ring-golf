import Uniform2754OrderedGapScatter
namespace Uniform2754.Small.Packed.Columns.Directed
open Finset Alias29.Radix
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option exponentiation.threshold 512

def state (v : ℕ) : ℚ := v / 2^102
def head (p a : ℕ) : ℚ := a / (2^68 * 32^p)
def kernel (p h : ℕ) : ℚ := (h : ℚ) * 32^p / 2^61
def bill (x : ℕ) : ℚ := x / 2^231

theorem product (p v a h : ℕ) :
    state v * head p a * kernel p h = bill (v*a*h) := by
  unfold state head kernel bill
  push_cast
  field_simp

theorem term {p v a h : ℕ} {x y : ℚ} (hx : x ≤ head p a)
    (nn : 0 ≤ y) (hy : y ≤ kernel p h) :
    state v * x * y ≤ bill (v*a*h) := by
  rw [←product]
  have hv : 0 ≤ state v := by unfold state;positivity
  have ha : 0 ≤ head p a := by unfold head;positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hx hv) hy nn (mul_nonneg hv ha)

theorem bill_sum {ι : Type} (S : Finset ι) (f : ι → ℕ) :
    bill (∑ i ∈ S, f i) = ∑ i ∈ S, bill (f i) := by
  simp only [bill,Nat.cast_sum,sum_div]

variable {s m : ℕ} {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {X : ℕ → ℕ → ℚ}

theorem short_le (fit : Bounded s m (fun p z => v z * A z p))
    (top : ∀ z < s, ∀ p < m, X z p ≤ head p (A z p))
    {H : ℕ → ℕ → ℕ → ℕ} (size : ∀ c < 2, ∀ p < m, ∀ t < m-p, H c p t ≤ 2^64)
    {c d : ℕ} (hc : c < 2) (hd : d < s+m-1)
    {Y : ℕ → ℕ → ℚ} (positive : ∀ p < m, ∀ t < m-p, 0 ≤ Y p t)
    (bound : ∀ p < m, ∀ t < m-p, Y p t ≤ kernel p (H c p t)) :
    (∑ p ∈ range m, ∑ z ∈ range s, ∑ t ∈ range (m-p),
      if z+p+t=d then state (v z) * X z p * Y p t else 0) ≤
    bill (limb base (packedShort base s m
      (word base s m (fun p z => v z * A z p)) H) (d+c*(s+m-1))) := by
  rw [fit.short size hc hd]
  simp only [bucket,bill_sum]
  refine sum_le_sum fun p hp => sum_le_sum fun z hz => sum_le_sum fun t ht => ?_
  simp only [mem_range] at hp hz ht
  split
  · exact term (top z hz p hp) (positive p hp t ht) (bound p hp t ht)
  · simp [bill]

theorem scatter_le (fit : Bounded s m (fun p z => v z * A z p))
    (top : ∀ z < s, ∀ p < m, X z p ≤ head p (A z p))
    {N : ℕ} {K : ℕ → ℕ → ℕ} (size : ∀ p < m, ∀ j < N, K p j ≤ 2^64)
    {j : ℕ} (hj : j < N)
    {Y : ℕ → ℚ} (positive : ∀ p < m, 0 ≤ Y p)
    (bound : ∀ p < m, Y p ≤ kernel p (K p j)) :
    (∑ p ∈ range m, (∑ z ∈ range s, state (v z) * X z p) * Y p) ≤
    bill (limb base (scatter s m (word base s m (fun p z => v z * A z p))
      (fun p => encode base N (K p))) j) := by
  rw [scatter_limb fit size hj]
  simp only [payment,sum_mul,bill_sum]
  refine sum_le_sum fun p hp => sum_le_sum fun z hz => ?_
  simp only [mem_range] at hp hz
  exact term (top z hz p hp) (positive p hp) (bound p hp)

#print axioms short_le
#print axioms scatter_le
end
end Uniform2754.Small.Packed.Columns.Directed

namespace Uniform2754.Small.Packed.Columns.Directed
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

/-- A single rounded table can be reused for all late population sizes. -/
def raw (p t r : ℕ) : ℚ := (r : ℚ) * 32^p * 16^t / 2^61

theorem raw_bound {p t r a b : ℕ} (hb : 0 < b)
    (cert : a * 2^61 ≤ r * 32^p * 16^t * b) :
    (a : ℚ) / b ≤ raw p t r := by
  unfold raw
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by positivity)]
  exact_mod_cast cert

theorem late_bound {p t r h n : ℕ} {x : ℚ} (hx : x ≤ raw p t r)
    (cert : r * n.choose t ≤ h * 128^t) :
    ((n.choose t : ℚ) / 2048^t) * x ≤ kernel p h := by
  refine le_trans (mul_le_mul_of_nonneg_left hx (by positivity)) ?_
  have he : (2048:ℚ)^t = 16^t * 128^t := by rw [←mul_pow];norm_num
  have hi : (r : ℚ) * n.choose t ≤ (h : ℚ) * 128^t := by exact_mod_cast cert
  unfold raw kernel
  rw [he]
  calc
    _ = ((r:ℚ) * n.choose t) * 32^p / (128^t * 2^61) := by field_simp
    _ ≤ ((h:ℚ) * 128^t) * 32^p / (128^t * 2^61) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem head_bound {p a b x : ℕ} (hb : 0 < b)
    (cert : x * (2^68 * 32^p) ≤ a * b) :
    (x : ℚ) / b ≤ head p a := by
  unfold head
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by positivity)]
  exact_mod_cast cert

theorem state_bound {x v : ℕ} (cert : x ≤ v * 2^129) : bill x ≤ state v := by
  unfold bill state
  have h : (x:ℚ) ≤ v * (2:ℚ)^129 := by exact_mod_cast cert
  calc
    _ ≤ (v * (2:ℚ)^129) / 2^231 := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by ring

#print axioms raw_bound
#print axioms late_bound
#print axioms head_bound
#print axioms state_bound
end
end Uniform2754.Small.Packed.Columns.Directed
