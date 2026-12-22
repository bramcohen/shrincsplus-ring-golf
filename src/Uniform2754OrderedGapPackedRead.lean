import Uniform2754OrderedGapPackedColumns

-- Uniform2754OrderedGapPackedShort
namespace Uniform2754.Small.Packed.Columns
open Polynomial Finset Alias29.Radix
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def block (B s : ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ) :=
  ∑ z ∈ range s, f p z * B^z

theorem word_by_state (B s m : ℕ) (v : ℕ → ℕ) (T : ℕ → ℕ → ℕ) :
    word B s m (fun p z => v z * T z p) =
      ∑ z ∈ range s, v z * (B^z * ∑ p ∈ range m, T z p * (B^s)^p) := by
  unfold word
  rw [sum_comm]
  simp only [mul_sum,pow_add,mul_comm _ s,pow_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem block_eq {B s m : ℕ} (f : ℕ → ℕ → ℕ) (hb : 1 < B)
    (fit : ∀ p < m, ∀ z < s, f p z < B) {p : ℕ} (hp : p < m) :
    limb (B^s) (word B s m f) p = block B s f p := by
  have e : word B s m f = encode (B^s) m (block B s f) := by
    simp only [word,encode,block,sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
    rw [pow_add,Nat.mul_comm i s,pow_mul];ring
  rw [e,limb,←field]
  refine extract _ (by positivity) m _ ?_ p hp
  intro i hi
  have bound (k : ℕ) (hk : k ≤ s) : block B k f i < B^k := by
    induction k with
    | zero => simp [block]
    | succ k ih =>
      have h := ih (by omega)
      have g := Nat.mul_le_mul_right (B^k) (show f i k+1 ≤ B from fit i hi k hk)
      rw [Nat.add_mul,one_mul] at g
      rw [block,sum_range_succ,pow_succ']
      unfold block at h
      omega
  exact bound s le_rfl

def terms (s m p : ℕ) (H : ℕ → ℕ → ℕ → ℕ) : ℕ[X] :=
  ∑ c ∈ range 2, ∑ t ∈ range (m-p),
    C (H c p t) * X^(p+t+c*(s+m-1))

def priced (s m : ℕ) (f : ℕ → ℕ → ℕ) (H : ℕ → ℕ → ℕ → ℕ) : ℕ[X] :=
  ∑ p ∈ range m, (∑ z ∈ range s, C (f p z) * X^z) * terms s m p H

def packedShort (B s m x : ℕ) (H : ℕ → ℕ → ℕ → ℕ) :=
  ∑ p ∈ range m, limb (B^s) x p * (terms s m p H).eval B

def bucket (s m : ℕ) (f : ℕ → ℕ → ℕ) (H : ℕ → ℕ → ℕ → ℕ) (c d : ℕ) :=
  ∑ p ∈ range m, ∑ z ∈ range s, ∑ t ∈ range (m-p),
    if z+p+t=d then f p z * H c p t else 0

theorem eval_short {B s m : ℕ} (f : ℕ → ℕ → ℕ) (H : ℕ → ℕ → ℕ → ℕ) (hb : 1 < B)
    (fit : ∀ p < m, ∀ z < s, f p z < B) :
    packedShort B s m (word B s m f) H = (priced s m f H).eval B := by
  simp only [packedShort,priced,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact sum_congr rfl fun p hp =>
    congrArg (· * (terms s m p H).eval B) (block_eq f hb fit (mem_range.mp hp))

theorem priced_coeff (s m : ℕ) (f : ℕ → ℕ → ℕ) (H : ℕ → ℕ → ℕ → ℕ)
    {c d : ℕ} (hc : c < 2) (hd : d < s+m-1) :
    (priced s m f H).coeff (d+c*(s+m-1)) = bucket s m f H c d := by
  simp only [priced,terms,sum_mul]
  simp only [mul_sum,finsetSum_coeff,bucket]
  refine sum_congr rfl fun p hp => sum_congr rfl fun z hz => ?_
  have one (a t : ℕ) :
      C (f p z) * X^z * (C (H a p t) * X^(p+t+a*(s+m-1))) =
        (C (f p z * H a p t) * X^(z+p+t+a*(s+m-1)) : ℕ[X]) := by
    rw [map_mul];simp only [pow_add];ring
  rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
  · refine sum_congr rfl fun t _ => ?_
    rw [one,coeff_C_mul_X_pow]
    by_cases e : z+p+t=d
    · simp [e]
    simp [Ne.symm e,e]
  intro a ha ne
  refine sum_eq_zero fun t ht => ?_
  have l := mem_range.mp hz
  have r := mem_range.mp ht
  have h := mem_range.mp ha
  have bad : z+p+t+a*(s+m-1) ≠ d+c*(s+m-1) := by
    interval_cases a <;> interval_cases c <;> simp only [zero_mul,one_mul] <;> omega
  rw [one,coeff_C_mul_X_pow]
  split <;> omega

theorem short_eq {B s m : ℕ} (f : ℕ → ℕ → ℕ) (H : ℕ → ℕ → ℕ → ℕ) (hb : 1 < B)
    (fit : ∀ p < m, ∀ z < s, f p z < B) (cap : (priced s m f H).eval 1 < B)
    {c d : ℕ} (hc : c < 2) (hd : d < s+m-1) :
    limb B (packedShort B s m (word B s m f) H) (d+c*(s+m-1)) = bucket s m f H c d := by
  rw [eval_short f H hb fit,polynomial_limb _ _ cap,priced_coeff _ _ _ _ hc hd]

#print axioms short_eq
end
end Uniform2754.Small.Packed.Columns

-- Uniform2754OrderedGapPackedBounds
namespace Uniform2754.Small.Packed.Columns
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 512

private theorem sum_cap {n A k : ℕ} (hn : n ≤ k) (f : ℕ → ℕ) (h : ∀ i < n, f i ≤ A) :
    (∑ i ∈ range n, f i) ≤ k * A := by
  refine le_trans (sum_le_sum (fun i hi => h i (mem_range.mp hi))) ?_
  simpa only [sum_const,card_range,smul_eq_mul] using Nat.mul_le_mul_right A hn

def base : ℕ := 2^256

variable {s m : ℕ} {f : ℕ → ℕ → ℕ} {H : ℕ → ℕ → ℕ → ℕ}

structure Bounded (s m : ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  states : s ≤ 25
  cols : m ≤ 25
  size : ∀ p < m, ∀ z < s, f p z ≤ 2^176

/-- Bounds on the two factors suffice even when their product is packed
directly from the per-state table. -/
theorem bounded_of_factors (v : ℕ → ℕ) (T : ℕ → ℕ → ℕ)
    (hs : s ≤ 25) (hm : m ≤ 25)
    (hv : ∀ z < s, v z ≤ 2^104) (ht : ∀ z < s, ∀ p < m, T z p ≤ 2^72) :
    Bounded s m (fun p z => v z * T z p) := by
  refine ⟨hs,hm,fun p hp z hz => ?_⟩
  exact (Nat.mul_le_mul (hv z hz) (ht z hz p hp)).trans (by decide +kernel)

theorem Bounded.fit (h : Bounded s m f) :
    ∀ p < m, ∀ z < s, f p z < base :=
  fun p hp z hz => (h.size p hp z hz).trans_lt (by decide +kernel)

theorem Bounded.cap (h : Bounded s m f)
    (hh : ∀ c < 2, ∀ p < m, ∀ t < m-p, H c p t ≤ 2^64) :
    (priced s m f H).eval 1 < base := by
  simp only [priced,terms,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
  refine lt_of_le_of_lt (sum_cap h.cols _ (A:=(25*2^176)*(2*(25*2^64))) ?_)
    (by decide +kernel)
  intro p hp
  exact Nat.mul_le_mul (sum_cap h.states _ (h.size p hp))
    (sum_cap (le_refl 2) _ fun c hc =>
      sum_cap ((Nat.sub_le m p).trans h.cols) _ (hh c hc p hp))

theorem Bounded.short (h : Bounded s m f)
    (hh : ∀ c < 2, ∀ p < m, ∀ t < m-p, H c p t ≤ 2^64)
    {c d : ℕ} (hc : c < 2) (hd : d < s+m-1) :
    limb base (packedShort base s m (word base s m f) H) (d+c*(s+m-1)) =
      bucket s m f H c d :=
  short_eq f H (by decide +kernel) h.fit (h.cap hh) hc hd

def packedSum (s x : ℕ) :=
  (x * ((base^s-1)/(base-1))) >>> (256*(s-1))

def select (s x p : ℕ) :=
  (packedSum s x >>> (256*s*p)) &&& (2^192-1)

theorem Bounded.select_eq (h : Bounded s m f) {p : ℕ} (hp : p < m) :
    select s (word base s m f) p = ∑ z ∈ range s, f p z := by
  have cap : (∑ r ∈ range m, ∑ z ∈ range s, f r z)*s < base := by
    refine lt_of_le_of_lt (Nat.mul_le_mul
      (sum_cap h.cols _ (fun r hr => sum_cap h.states _ (h.size r hr))) h.states)
      (by decide +kernel)
  have b := column_sum f (by decide +kernel : 1 < base) cap hp
  have fit : (∑ z ∈ range s, f p z) < 2^192 :=
    lt_of_le_of_lt (sum_cap h.states _ (h.size p hp)) (by decide +kernel)
  unfold select packedSum
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul,←pow_add,show 256*(s-1)+256*s*p=256*(p*s+(s-1)) by ring,
      pow_mul]
  let x := word base s m f * ((base^s-1)/(base-1))
  change x / base^(p*s+(s-1)) % 2^192 = _
  rw [←Nat.mod_mod_of_dvd _ (show 2^192 ∣ base by exact pow_dvd_pow 2 (by decide : 192 ≤ 256))]
  change limb base x (p*s+(s-1)) % 2^192 = _
  rw [b,Nat.mod_eq_of_lt fit]

#print axioms Bounded.short
#print axioms Bounded.select_eq
end
end Uniform2754.Small.Packed.Columns
