import Alias29ContactsPairSigns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H]
  (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool) (l : H → Role)
  (p : Pick H) (v : Bool) (t : Quad) (X : ℚ)

def singleStay (r : Choice) (X : ℚ) : ℚ :=
  if r.shape ≠ .dark ∧ (r.shape.atSlot 3).live=true then X else 1

omit [DecidableEq H] in
theorem singlePower (r : H → Choice) : (∏ j, singleStay (r j) X) = X^stays r := by
  rw [stays,←prod_const,prod_filter]
  rfl

def slice (b : ℕ) (g : Status) (p : Option Bool) (v : Bool) (t : Quad) (X : ℚ) (r : Choice) :=
  ∑ z : Fin (radix b), raw g p v r * Masks.ind (offerAt b (r.run.atom 1) z ≤ t) * singleStay r X

def single (u b : ℕ) (f : Fin 4 → Bool) (l : Role) (g : Status) (p : Option Bool)
    (v : Bool) (t : Quad) (X : ℚ) :=
  ∑ i, slice b g p v t X ((offers g u b f l).get i)

theorem powerSlice :
    (∏ j, single u b f (l j) (g j) (p j) v t X) =
      ∑ i : Choices g u b f l, ∑ z : H → Fin (radix b),
        rawProd g p (picked i) v *
        (∏ j, Masks.ind (offerAt b ((picked i j).run.atom 1) (z j) ≤ t)) * X^stays (picked i) := by
  unfold single
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro i _
  unfold slice
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  rw [prod_mul_distrib,prod_mul_distrib,←singlePower]
  rfl

theorem byDigit (d : Mask) (a : Fin (radix b)) :
    (∑ i : Choices g u b f l, ∑ z : H → Fin (radix b),
      rawProd g p (picked i) v * Masks.ind (matchesMask b d (picked i) z a) * X^stays (picked i)) =
    ∑ x : Masks.Mask, orientation d x *
        ∏ j, single u b f (l j) (g j) (p j) v (testRank b a x) X := by
  simp_rw [powerSlice,signedMask,mul_sum,sum_mul]
  conv_lhs =>
    arg 2;ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  ring
#print axioms byDigit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
