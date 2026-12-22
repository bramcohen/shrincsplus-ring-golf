import Uniform2754ChainLateProofDpDirectScale
namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
open Short2755.Primary.RootGame.Alias29.Reentry.Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Type} [Fintype H] [DecidableEq H]

theorem loadLimit (p : Pick H) : load p false + load p true ≤ Fintype.card H := by
  have dis : Disjoint (univ.filter fun j => p j=some false) (univ.filter fun j => p j=some true) := by
    rw [disjoint_left]
    intro i hi hj
    exact Bool.false_ne_true (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  rw [load,load,←card_union_of_disjoint dis]
  exact card_le_univ _

def weightAt (ρ : H → Bool → ℕ) (n R d e : ℕ) :=
  unpack R (code ρ n R) (slotIndex n d e)

theorem priceBound (bits top stop n k D T R unit : ℕ) (ρ : H → Bool → ℕ)
    (f F : ℕ → ℕ → ℕ) (size : Fintype.card H ≤ n) (hk : k+top ≤ n)
    (lo : top < stop)
    (base : countPoint ρ 1 1 < R)
    {cap : ℕ} (hv : ∀ d < top+1, ∀ e < top+1, scaled D T top f d e ≤ cap)
    (small : cap * countPoint ρ 1 1 < 2^bits)
    (skip : ∀ d < stop, top < d → ∀ e ≤ d, weightAt ρ n R d e = 0)
    (bound : ∀ d ≤ top, ∀ e ≤ d, weightAt ρ n R d e ≠ 0 → F d e ≤ f d e * unit) :
    (∑ d ∈ range stop, D^(n-d) * ∑ e ∈ range (d+1),
      weightAt ρ n R d e * (T^(n-(k+d))*F d e)) ≤
    D^(n-top) * T^(n-k-top) *
      slice bits ((top+1)*(top+1)-1) (collect bits top D T f *
        countPoint ρ ((2^bits)^(top+2)) ((2^bits)^(top+1))) * unit := by
  rw [scaledProduct bits top n k D T R ρ f size hk base hv small, sum_mul]
  let term := fun d => D^(n-d) * ∑ e ∈ range (d+1),
    weightAt ρ n R d e * (T^(n-(k+d))*F d e)
  have restr : (∑ d ∈ range (top+1), term d) = ∑ d ∈ range stop, term d := by
    apply sum_subset (range_mono lo)
    intro d hd he
    simp only [mem_range] at hd he
    unfold term
    rw [sum_eq_zero, mul_zero]
    intro e h
    rw [skip d hd (by omega) e (by exact Nat.le_of_lt_succ (mem_range.mp h)), zero_mul]
  change (∑ d ∈ range stop, term d) ≤ _
  rw [← restr]
  refine sum_le_sum fun d hd => ?_
  unfold term
  rw [mul_assoc, sum_mul]
  apply Nat.mul_le_mul_left
  refine sum_le_sum fun e he => ?_
  change weightAt ρ n R d e * _ ≤ weightAt ρ n R d e * _ * unit
  rw [mul_assoc, mul_assoc]
  by_cases z : weightAt ρ n R d e = 0
  · simp [z]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bound d
    (Nat.le_of_lt_succ (mem_range.mp hd)) e (Nat.le_of_lt_succ (mem_range.mp he)) z))

theorem aboveLength (ρ : H → Bool → ℕ) (n R d e : ℕ) (size : Fintype.card H ≤ n)
    (base : countPoint ρ 1 1 < R) (hd : d ≤ n) (he : e ≤ d) (h : Fintype.card H < d) :
    weightAt ρ n R d e = 0 := by
  rw [weightAt, singleBand ρ size base hd he]
  refine sum_eq_zero fun p _ => if_neg ?_
  have := loadLimit p
  omega

#print axioms priceBound
#print axioms aboveLength
end
end Uniform2754.DirectKernel
