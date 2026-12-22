import Uniform2754ChainLateProofDpDirectGrid
import Alias29ContactsPairBinomial
namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
open Short2755.Primary.RootGame.Alias29.Reentry.Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {m : ℕ} {H : Type} [Fintype H] [DecidableEq H]

def reverseSlot (p : Fin m × Fin m) := m*m-1-groupIndex p

theorem inSquare (p : Fin m × Fin m) : groupIndex p < m*m := by
  have s := Nat.mul_le_mul_right m p.1.isLt
  rw [Nat.succ_mul] at s
  unfold groupIndex
  omega

theorem reverseUnique : Function.Injective (reverseSlot (m:=m)) := by
  intro a b eq
  have := inSquare a
  have := inSquare b
  unfold reverseSlot at eq
  apply groupUnique
  omega

theorem sits (a b : ℕ) (p : Fin m × Fin m) :
    reverseSlot p + ((m+1)*a+m*b) = m*m-1 ↔ a+b=p.1.val ∧ a=p.2.val := by
  have small := inSquare p
  unfold reverseSlot
  rw [show (m+1)*a+m*b=(a+b)*m+a by ring]
  have ok : groupIndex p ≤ m*m-1 := by omega
  rw [show m*m-1-groupIndex p+((a+b)*m+a)=m*m-1 ↔ (a+b)*m+a=groupIndex p by omega]
  constructor
  · intro e
    have bound : a+b < m := by
      by_contra! bad
      have h := Nat.mul_le_mul_right m bad
      omega
    have e' : (⟨a+b,bound⟩,⟨a,by omega⟩) = p := groupUnique e
    exact ⟨congrArg (fun t : Fin m × Fin m => t.1.val) e',
      congrArg (fun t : Fin m × Fin m => t.2.val) e'⟩
  intro h
  rw [h.1,h.2]
  rfl

def rowWords (bits m : ℕ) (f : ℕ → ℕ → ℕ) :=
  pack (2^bits) (fun p : Fin m × Fin m => f p.1.val p.2.val) reverseSlot

theorem rowProduct (bits m : ℕ) (ρ : H → Bool → ℕ) (f : ℕ → ℕ → ℕ)
    {cap : ℕ} (hv : ∀ d < m, ∀ e < m, f d e ≤ cap)
    (small : cap * countPoint ρ 1 1 < 2^bits) :
    slice bits (m*m-1) (rowWords bits m f * countPoint ρ ((2^bits)^(m+1)) ((2^bits)^m)) =
      ∑ d ∈ range m, ∑ e ∈ range (d+1),
        (∑ p : Pick H, if load p false + load p true = d ∧ load p false = e then ticks ρ p else 0) * f d e := by
  have total : (∑ p, ticks ρ p) = countPoint ρ 1 1 := by
    simpa only [pack, one_pow, mul_one] using packPoint ρ 1 0 0
  rw [slice_eq, rowWords, ← packPoint, recoverCross _ _ _ _ _ reverseUnique
    (fun p => hv _ p.1.isLt _ p.2.isLt) (by rw [total]; exact small), sum_comm, Fintype.sum_prod_type]
  simp only [addressAt, sits]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun d _ => ?_
  have h : d.val+1 ≤ m := d.isLt
  rw [Fin.sum_univ_eq_sum_range (fun e => ∑ p : Pick H,
    if load p false + load p true = d.val ∧ load p false = e then f d.val e * ticks ρ p else 0)]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono h) ?_)
  · refine sum_congr rfl fun e _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun p _ => ?_
    split <;> simp [Nat.mul_comm]
  intro e _ ne
  rw [mem_range] at ne
  refine sum_eq_zero fun p _ => ?_
  exact if_neg (by omega)

#print axioms rowProduct
end
end Uniform2754.DirectKernel
