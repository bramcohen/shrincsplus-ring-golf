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

theorem extraction (R Z : ℕ) (low : atPower g u b f m p v d 1 < R)
    (high : atPower g u b f m p v d R = Z) (F : ℕ → ℚ) :
    sumRaw g u b f m p v (fun r z => avg (fun a => Masks.ind (matchesMask b d r z a)) * F (stays r)) =
      extractSum (Fintype.card H) b R Z F := by
  rw [powerEq] at high low
  simp only [pack,one_pow,mul_one] at low
  replace low : ∑ e, units g u b f m p v d e < R := by exact_mod_cast low
  replace high := Nat.cast_injective (R:=ℚ) high
  rw [integral,extractSum,←high]
  congr 1
  have h : ∀ e ∈ univ, degreeOf g u b f m e ∈ range (Fintype.card H+1) :=
    fun e _ => mem_range.mpr (shortDegree _ _ _ _ _ e)
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro i hi
  rw [recover _ _ _ _ (shortDegree _ _ _ _ _) low i (mem_range.mp hi),atDegree,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro e he
  rw [(mem_filter.mp he).2]
#print axioms extraction
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
