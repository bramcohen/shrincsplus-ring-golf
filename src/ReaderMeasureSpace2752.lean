import Uniform2752ReaderPositiveDraw
import Uniform2752ReaderExchange
import Uniform2752ReaderTagLaw

/-! The common fine index, with the suffix outside the completion kernel.
See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage Finset
open Alias29.U2752.Coupled (Cells)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option exponentiation.threshold 550

abbrev Column := Fin (2^128) × Fin (2^128)
abbrev Tape (n : ℕ) := Fin n → Ans
abbrev Words (N : Finset Query) := Cells N → Ans

theorem columns : Fintype.card Column = 2^256 := by
  rw [Fintype.card_prod,Fintype.card_fin,← pow_add]

structure Space where
  early : Draw
  aux : early.I → Column → Draw
  free : (a : early.I) → (j : Column) → (aux a j).I → Finset Query

namespace Space
variable (s : Space) (n : ℕ)
abbrev Fine := Σ a, Σ j, (s.aux a j).I
def cells (i : s.Fine) := s.free i.1 i.2.1 i.2.2
abbrev Pair (i : s.Fine) := Words (s.cells i) × Tape n
abbrev Leaf := Σ i : s.Fine, s.Pair n i

def price (i : s.Fine) : ℚ :=
  s.early.wt i.1 / Fintype.card Column * (s.aux i.1 i.2.1).wt i.2.2

def wt (b : s.Leaf n) : ℚ := s.price b.1 / Fintype.card (s.Pair n b.1)

theorem group (f : s.Fine → ℚ) :
    (∑ b : s.Leaf n, s.wt n b * f b.1) = ∑ i, s.price i * f i := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  have hp : (Fintype.card (s.Pair n i) : ℚ) ≠ 0 := by positivity
  simp only [wt,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem price_total : ∑ i, s.price i = 1 := by
  rw [Fintype.sum_sigma]
  refine Eq.trans (sum_congr rfl ?_) s.early.total
  intro a _
  rw [Fintype.sum_sigma]
  simp only [price,← mul_sum,Draw.total,mul_one,sum_const,card_univ,nsmul_eq_mul]
  have hp : (Fintype.card Column : ℚ) ≠ 0 := by positivity
  field_simp

theorem unit : ∑ b, s.wt n b = 1 := by
  simpa only [mul_one] using (s.group n (fun _ => 1)).trans
    (by simpa only [mul_one] using s.price_total : (∑ i, s.price i * 1) = 1)

def draw : Draw where
  I := s.Leaf n
  wt := s.wt n
  pos b := by
    have a := s.early.pos b.1.1
    have l := (s.aux b.1.1 b.1.2.1).pos b.1.2.2
    unfold wt price
    positivity
  total := s.unit n

#print axioms group
#print axioms price_total
#print axioms unit
end Space
#print axioms columns
end
end Uniform2752.Reader.Prep.Measure
