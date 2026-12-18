import Uniform2754ChainActiveCheck
import Alias29Radix
namespace Uniform2754.Small.Digits
open Finset Alias29.Radix ChainActive
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 50000

def base : ℕ := 2^264
def cell : ℕ := base^13

theorem below {R n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < R) : encode R n f < R^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have lt := ih fun i hi => h i (by omega)
    have e := Nat.mul_le_mul_left (R^n) (show f n+1 ≤ R from h n (by omega))
    unfold encode at *
    rw [sum_range_succ,pow_succ]
    rw [mul_add, mul_one, Nat.mul_comm _ (f n)] at e
    omega

theorem agree {R n : ℕ} {f g : ℕ → ℕ} (hr : 0 < R)
    (hf : ∀ i < n, f i < R) (hg : ∀ i < n, g i < R)
    (eq : encode R n f = encode R n g) (i : ℕ) (hi : i<n) : f i = g i := by
  rw [←extract _ hr _ f hf _ hi,←extract _ hr _ g hg _ hi,eq]

def digits (s : ℕ) (M : Matrix) (a c j : ℕ) :=
  if a+c ≤ s then
    if j=0 then M a c 0 + ∑ i ∈ range 12, M a c (i+1) else M a c j
  else 0

def Sized (s : ℕ) (M : Matrix) := ∀ a c, a+c ≤ s → ∀ j < 13, M a c j < 2^256

theorem valid {s : ℕ} {M : Matrix} (h : Sized s M) (a c j : ℕ) (hj : j < 13) :
    digits s M a c j < base := by
  unfold digits
  split
  · rename_i ok
    split
    · have sum : ∑ i ∈ range 12, M a c (i+1) ≤ ∑ _ ∈ range 12, (2:ℕ)^256 :=
        sum_le_sum fun i hi => (h _ _ ok _ (Nat.succ_lt_succ (mem_range.mp hi))).le
      simp only [sum_const,card_range,smul_eq_mul] at sum
      have e := h _ _ ok 0 (by decide)
      unfold base
      omega
    · exact (h _ _ ok _ hj).trans (by unfold base;decide)
  · unfold base;decide

def pack (s : ℕ) (M : Matrix) :=
  encode (cell^(s+1)) (s+1) fun c =>
    encode cell (s+1) fun a =>
      encode base 13 (digits s M a c)

theorem packUnique {s : ℕ} {M N : Matrix} (hm : Sized s M) (hn : Sized s N)
    (eq : pack s M = pack s N) (a c : ℕ) (ac : a+c ≤ s) (j : ℕ) (hj : j<13) :
    M a c j = N a c j := by
  have b : 0 < base := by unfold base;decide
  have e : 0 < cell := by unfold cell;positivity
  have lim {P : Matrix} (h : Sized s P) (a c : ℕ) :
      encode base 13 (digits s P a c) < cell := below (valid h _ _)
  unfold pack at eq
  have y := agree (by positivity) (fun c _ => below (fun a _ => lim hm a c))
    (fun c _ => below (fun a _ => lim hn a c)) eq c (by omega)
  have z := agree e (fun a _ => lim hm a c) (fun a _ => lim hn a c) y a (by omega)
  have u := agree b (valid hm a c) (valid hn a c) z
  have tail (i : ℕ) (hi : i<12) : M a c (i+1)=N a c (i+1) := by
    simpa [digits,ac] using u (i+1) (by omega)
  cases j with
  | zero =>
    have same : ∑ i ∈ range 12, M a c (i+1) = ∑ i ∈ range 12, N a c (i+1) :=
      sum_congr rfl fun i hi => tail i (mem_range.mp hi)
    simpa [digits,ac,same] using u 0 (by omega)
  | succ i => exact tail i (by omega)

#print axioms packUnique
end
end Uniform2754.Small.Digits
