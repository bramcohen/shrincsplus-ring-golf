import Alias29ContactsPairLinearize
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H]
def polarity (d : Mask) (i : Fin 4) (x : Bool) : ℚ :=
  if i ∈ d then if x then 1 else 0 else if x then -1 else 1
def orientation (d : Mask) (x : Masks.Mask) := ∏ i, polarity d i (x i)
def testRank (b : ℕ) (a : Fin (radix b)) (x : Masks.Mask) : Quad :=
  fun i => if x i then vec b a i else cap b+1

theorem signOne (d : Mask) (i : Fin 4) (P : H → Prop) :
    Masks.ind ((∃ j,P j) ↔ i∉d) =
      ∑ v : Bool, polarity d i v * ∏ j, Masks.ind (v=true → ¬P j) := by
  simp only [←Masks.allProduct]
  simp only [Fintype.sum_bool,polarity,Masks.ind]
  by_cases e : ∃ j,P j
  · have h := not_forall_not.mpr e
    by_cases k : i ∈ d <;> simp [k,e,h]
  have h := not_exists.mp e
  by_cases k : i ∈ d <;> simp [k,e,h]

theorem testOne (b : ℕ) (a z : Fin (radix b)) (r : Choice) (x : Masks.Mask) :
    (∏ i, Masks.ind (x i=true → ¬vec b a i < offerAt b (r.run.atom 1) z i)) =
      Masks.ind (offerAt b (r.run.atom 1) z ≤ testRank b a x) := by
  rw [←Masks.allProduct]
  apply congrArg Masks.ind
  apply propext
  apply forall_congr'
  intro i
  have u := offerBound b (r.run.atom 1) z i
  cases h : x i <;> simp [testRank,h,u]

theorem signedMask (b : ℕ) (d : Mask) (r : H → Choice) (z : H → Fin (radix b)) (a : Fin (radix b)) :
    Masks.ind (matchesMask b d r z a) =
      ∑ x : Masks.Mask, orientation d x *
        ∏ j, Masks.ind (offerAt b ((r j).run.atom 1) (z j) ≤ testRank b a x) := by
  rw [matchesMask,Masks.allProduct]
  simp only [hitDigit,signOne]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,prod_comm (s:=univ) (t:=univ)]
  simp only [testOne,orientation]
#print axioms signedMask
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
