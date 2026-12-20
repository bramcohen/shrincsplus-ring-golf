import Uniform2754HighSourceOrderedEventOrdGuardEight

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
open _root_.Short2755.Primary.RootGame.Alias29.FastPairs (cell)

def termBy (u : ℕ → ℕ) (J : Atoms) (q c : ℕ) : ℤ :=
  let f := fun S d e => u (cut S d e).index
  (-1:ℤ)^J.card *
    terms q c (f J true true + f J true false + (f J false true + f J false false))
      (f (J.erase 2) false true + f (J.erase 2) false false)
      (2039 + allowance J 0 2 + allowance J 1 2 + allowance J 2 4)

theorem term_expansion (u : ℕ → ℕ) (h : u 16 = 0) (q c : ℕ) :
    (∑ J : Atoms, termBy u J q c) = eightTerms q c u := by
  rw [eight]
  change (1:ℤ) * terms q c (u 0+u 0+(u 0+u 0)) (u 0+u 0) 2047 +
    (-1 * terms q c (u 0+u 0+(u 16+u 2)) (u 16+u 2) 2045 +
    (-1 * terms q c (u 0+u 0+(u 8+u 4)) (u 8+u 4) 2045 +
    (-1 * terms q c (u 16+u 16+(u 1+u 1)) (u 0+u 0) 2043 +
    (1 * terms q c (u 0+u 0+(u 16+u 6)) (u 16+u 6) 2043 +
    (1 * terms q c (u 16+u 16+(u 16+u 3)) (u 16+u 2) 2041 +
    (1 * terms q c (u 16+u 16+(u 9+u 5)) (u 8+u 4) 2041 +
    -1 * terms q c (u 16+u 16+(u 16+u 7)) (u 16+u 6) 2039)))))) = _
  have he : u 0+u 0+(u 0+u 0) = 4*u 0 := by omega
  rw [he]
  simp only [eightTerms,h,zero_add,←two_mul]
  ring

theorem words_exact (w : GuardWord) (q c : ℕ) :
    numerator w q c = eightTerms q c (cell w.a w.b w.c) := by
  rw [←term_expansion _ (by simp [cell])]
  unfold numerator
  apply sum_congr rfl
  intro J _
  rw [compCount_eq,bgCount,arrivalCount_eq]
  rfl

#print axioms words_exact
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
