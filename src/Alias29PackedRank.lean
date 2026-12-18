import Alias29Radix
import Alias29DigitBill
namespace Short2755.Primary.RootGame.Alias29.Contacts
open Finset _root_.Alias29.Transform _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {H A R : Type} [Fintype H] [DecidableEq H] [Fintype A] [Fintype R]
variable (d : H → A → Draw) (w : Path) (start : ℕ) (cap : Fin 4 → ℕ) (v : R → ℕ → ℕ)
  (wt : H → A → ℕ) (f : ℕ → ℕ)
def residue (j : H) (z : A) : ℕ :=
  if (d j z).path.site (start+4) = w.site (start+4) then 1 else 0
def survivors (s : H → A) := ∑ j, residue d w start j (s j)
def rankMass (s : H → A) :=
  f (passCount d w start v s) * ∏ j, wt j (s j)
def encodeRanks (base : ℕ) : ℚ :=
  ∑ b ∈ box (fun i => cap i+1),
    coeff (fun i => cap i+1) (fun m => (f (admitted start v m):ℚ)) b *
      ∏ j, row (offer d w start cap)
        (fun j z => ((wt j z * base^residue d w start j z : ℕ):ℚ)) b j

variable (hd : ∀ j z (i : Fin 4), (d j z).digit (start+i.val) ≤ cap i)
    (hv : ∀ a (i : Fin 4), v a (start+i.val) ≤ cap i)
include hd hv

theorem exactRanks (base : ℕ) :
    encodeRanks d w start cap v wt f base =
    (pack base (rankMass d w start v wt f) (survivors d w start):ℚ) := by
  unfold encodeRanks
  rw [← coverageTransform d w start cap v _ (fun k => (f k:ℚ)) hd hv, pack, Nat.cast_sum]
  apply sum_congr rfl
  intro s _
  simp only [rankMass,passCount,survivors,← Nat.cast_prod,prod_mul_distrib,prod_pow_eq_pow_sum,
    Nat.cast_mul,mul_assoc]

theorem rankAt (base code : ℕ)
    (test : encodeRanks d w start cap v wt f base = (code:ℚ))
    (small : encodeRanks d w start cap v wt f 1 < (base:ℚ)) (i : ℕ) (hi : i ≤ Fintype.card H) :
    unpack base code i = atDegree (rankMass d w start v wt f) (survivors d w start) i := by
  rw [exactRanks d w start cap v wt f hd hv] at test small
  simp only [pack,one_pow,mul_one,Nat.cast_lt] at small
  rw [← Nat.cast_injective (R:=ℚ) test]
  refine recover _ _ _ (Fintype.card H+1) ?_ small _ (Nat.lt_succ_of_le hi)
  intro s
  have hh : survivors d w start s ≤ ∑ _ : H, 1 := by
    apply sum_le_sum
    intro j _
    unfold residue
    split <;> omega
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at hh
  exact Nat.lt_succ_of_le hh
#print axioms rankAt
end
end Short2755.Primary.RootGame.Alias29.Contacts
