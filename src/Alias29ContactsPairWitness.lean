import Alias29ContactsPairSlice
import Alias29Radix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800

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
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
