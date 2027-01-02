import Alias29ContactsPairSigns
import Alias29Radix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800
section
section
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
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

open Contacts Paths Finset _root_.Alias29.CDF _root_.Alias29.Radix
open scoped Classical
def rawNum (g : Status) (o : Option Bool) (v : Bool) (r : Choice) : ℕ :=
  if o=band g r then if v ∧ r.radius=2 then 0 else
    if r.shape=.dark then 16 else (r.shape.atom 1).copies*r.radius else 0

theorem rawScale (g : Status) (o : Option Bool) (v : Bool) (r : Choice) :
    (rawNum g o v r:ℚ) = 16 * raw g o v r := by
  unfold rawNum raw basePrice prepaid
  split_ifs <;> norm_num at * <;> ring

variable {H : Type} [Fintype H] [DecidableEq H]
  (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool) (m : Mask)
  (p : Pick H) (v : Bool) (d : Mask)
abbrev Evidence := Σ a : Labeling m H,
    Choices g u b f (role a) × (H → Fin (radix b)) × Fin (radix b)

def units (e : Evidence g u b f m) : ℕ :=
  if matchesMask b d (picked e.2.1) e.2.2.1 e.2.2.2 then
    ∏ j, rawNum (g j) (p j) v (picked e.2.1 j) else 0

def degreeOf (e : Evidence g u b f m) := stays (picked e.2.1)

theorem shortDegree (e : Evidence g u b f m) : degreeOf g u b f m e < Fintype.card H+1 :=
  Nat.lt_succ_of_le (card_le_univ _)

theorem unitsEq (e : Evidence g u b f m) :
    (units g u b f m p v d e:ℚ) = (16:ℚ)^Fintype.card H *
      (rawProd g p (picked e.2.1) v * Masks.ind (matchesMask b d (picked e.2.1) e.2.2.1 e.2.2.2)) := by
  simp only [units,Masks.ind,Nat.cast_ite,Nat.cast_zero,Nat.cast_prod,rawScale,prod_mul_distrib,
    prod_const,card_univ,rawProd]
  split <;> ring

theorem integral (F : ℕ → ℚ) :
    sumRaw g u b f m p v (fun r z => avg (fun a => Masks.ind (matchesMask b d r z a)) * F (stays r)) =
    (∑ e, (units g u b f m p v d e:ℚ) * F (degreeOf g u b f m e)) /
      ((16:ℚ)^Fintype.card H * radix b) := by
  rw [Fintype.sum_sigma]
  simp only [sumRaw,Fintype.sum_prod_type,avg,Fintype.card_fin,unitsEq,degreeOf,sum_div,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro t _
  rw [div_mul_eq_div_div,mul_assoc,mul_div_cancel_left₀ _ (by positivity)]
  ring

#print axioms integral
end

open Contacts Paths Finset _root_.Alias29.CDF _root_.Alias29.Radix
open scoped Classical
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
