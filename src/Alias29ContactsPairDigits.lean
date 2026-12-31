import Alias29ContactsPairWitness
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H]
 (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool) (m : Mask)
 (p : Pick H) (v : Bool) (d : Mask)
def atPower (X : ℕ) :=
 (16:ℚ)^Fintype.card H *
  ∑ a : Labeling m H, ∑ y : Fin (radix b), ∑ x : Masks.Mask, orientation d x *
    ∏ j, single u b f (role a j) (g j) (p j) v (testRank b y x) X
theorem powerEq (X : ℕ) :
  atPower g u b f m p v d X =
   (pack X (units g u b f m p v d) (degreeOf g u b f m):ℚ) := by
 rw [pack,Fintype.sum_sigma,Nat.cast_sum,atPower,mul_sum]
 apply sum_congr rfl
 intro a _
 simp_rw [←byDigit]
 rw [sum_comm,mul_sum,Fintype.sum_prod_type,Nat.cast_sum]
 apply sum_congr rfl
 intro i _
 rw [sum_comm,mul_sum,Fintype.sum_prod_type,Nat.cast_sum]
 apply sum_congr rfl
 intro z _
 rw [mul_sum,Nat.cast_sum]
 apply sum_congr rfl
 intro t _
 rw [Nat.cast_mul,Nat.cast_pow,unitsEq,degreeOf]
 simp only [mul_assoc]
def extractSum (q b R Z : ℕ) (F : ℕ → ℚ) :=
 (∑ i ∈ range (q+1), (unpack R Z i:ℚ)*F i) / ((16:ℚ)^q * radix b)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
