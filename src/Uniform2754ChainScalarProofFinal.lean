import Uniform2754ChainScalarProofJoin
import Uniform2754ChainScalarProofMasks
namespace Uniform2754.ChainScalarProof
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option exponentiation.threshold 10000

theorem strict_mass (t m : ℕ) (ht : t < 315) (hm : m < 16) :
    fr t m = ∑ s ∈ range 315, if mask t s &&& m = m then mass s else 0 :=
  rank_mask t m ht hm

abbrev Kernel := ℕ → ℕ → ℕ → ℕ

/-- The polynomial identity is needed at just one integer, alongside the
unrestricted mass bound. No assumption about signs of the individual masks. -/
structure Matches (G : Kernel) : Prop where
  size : ∀ k j, k+j ≤ 10 → ∀ i < 11,
      G k j i ≤ 2025*25^4 * 32400^k * 194400^j
  eval : ∀ k j, k+j ≤ 10 →
      ((∑ i ∈ range 11,G k j i * (2^224)^i : ℕ) : ℤ) =
        ∑ r ∈ range 5040, sample r k j

theorem under (k j : ℕ) (h : k+j ≤ 10) :
    2025*25^4 * 32400^k * 194400^j < (2:ℕ)^224 := by
  calc
    _ ≤ 2025*25^4 * 194400^k * 194400^j := by gcongr <;> norm_num
    _ = 2025*25^4 * 194400^(k+j) := by rw [pow_add,mul_assoc]
    _ ≤ 2025*25^4 * 194400^10 := by gcongr <;> norm_num
    _ < _ := by decide +kernel

theorem identify {G : Kernel} (p : Matches G) (k j i : ℕ) (h : k+j ≤ 10) (hi : i < 11) :
    G k j i = coeff k j i := by
  have e := p.eval k j h
  rw [raw_eq k j h, Int.ofNat_inj] at e
  rw [coeff,Nat.shiftRight_eq_div_pow,pow_mul,←e]
  exact (extract (B:=2^224) (by decide) 11 (G k j)
    (fun t ht => lt_of_le_of_lt (p.size k j h t ht) (under k j h)) i hi).symm

def next (G : Kernel) (f : ℕ → ℚ) (k : ℕ) :=
  ∑ i ∈ range 11, (∑ j ∈ range (11-k), G k j i * scale k j) * f i

theorem next_eq {G : Kernel} (p : Matches G) {f g : ℕ → ℚ}
    (eq : ∀ i < 11, f i = g i) (k : ℕ) :
    next G f k = act g k := by
  rw [next,act,rs_eq]
  apply sum_congr rfl
  intro i hi
  rw [eq i (mem_range.mp hi), step,rs_eq]
  apply congrArg (· * g i)
  apply sum_congr rfl
  intro j hj
  rw [identify p k j i (by have := mem_range.mp hj; omega) (mem_range.mp hi)]

theorem bound {G : Kernel} (p : Matches G) :
    (∑ k ∈ range 11, x^k / k.factorial * next G (next G guard) k) +
    (∑ n ∈ range 67, tailTerm (n+11)) < 1/2^25 := by
  have a : ∀ i < 11, next G guard i = act guard i :=
    fun i _ => next_eq p (fun _ _ => rfl) i
  have b := next_eq p a
  have u := scalar
  rw [front,tail,rs_eq,rs_eq] at u
  simp_rw [b]
  exact u

#print axioms strict_mass
#print axioms bound
end Uniform2754.ChainScalarProof
