import Alias29ContactsPairStridePoly
import Alias29ContactsPairContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000
variable (A : Lookup) (h : Complete A) (u b k d : ℕ) (wide i : Bool)
include h

theorem keyEq (e X : ℕ) (he : e≤d) :
    key A u b k d e wide i X =
     ∑ j ∈ range (nr k d),PairLite.weights A u b k d wide i e j * X^j := by
  rw [key]
  split
  · rename_i p
    symm
    apply foldedValue (k+d+1) (PairLite.kernel A u b k d e wide i) X
      (Paths.radix b^(k+d+1)) (PairLite.Bare.run (starts u b) k d e wide (X^6) i)
    intro o t
    trans poly (k+d+1) (X^6) (estimate u b k d e wide 7 i o t)
    · apply sum_congr rfl
      intro s hs
      rw [kernelRead _ _ _ _ _ _ _ _ _ _ _ h he (Nat.le_of_lt_succ (mem_range.mp hs))]
    rw [vacantPoly _ _ _ _ _ _ _ _ _ _ _ p he,claimEq]
  split
  · subst X
    simp only [seriesAcc,one_pow,mul_one]
  exact seriesAcc _ _

theorem capitalEq : capital A u b k d wide i =
    sumRows (PairLite.groups wide d) (nr k d) (PairLite.weights A u b k d wide i) := by
  rw [capital,sumRows,seriesAcc,seriesAcc]
  apply sum_congr rfl
  intro e he
  have p : e≤d := by
    have := mem_range.mp he
    cases wide <;> simp [PairLite.groups] at this <;> omega
  simp only [keyEq A h u b k d wide i e 1 p,one_pow,mul_one,seriesAcc]

theorem slabEq : slab A u b k d wide i =
    PairLite.rows (stride k d) (nr k d) (PairLite.weights A u b k d wide i) (PairLite.groups wide d) := by
  simp only [slab,PairLite.rows,leftAcc]
  apply sum_congr rfl
  intro e he
  have p : e≤d := by
    have := mem_range.mp he
    cases wide <;> simp [PairLite.groups] at this <;> omega
  rw [keyEq A h u b k d wide i e _ p]

theorem slabPayEq (G : Gain) (e : ℕ) :
    slabPay A u b k d wide i G e = PairLite.paid A u b k d wide i G e := by
  simp only [slabPay,slabCost,capitalEq A h,slabEq A h,PairLite.paid,PairLite.contracted,PairLite.dot,PairLite.vec,stride]
#print axioms slabPayEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
