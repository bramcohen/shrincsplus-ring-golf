import Uniform2754ChainRepairGapFurther
import Uniform2754ChainRepairGapSmallCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Plan
open Forest
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
variable (d : Plan n k r j i y xs)
def headroom (a : Fin n) := if a∈names xs then (latest xs a).i else 0
def uplift (a : Fin n) := (2:ℚ)^(headroom (xs:=xs) a-d.w.depth)
def extraRate (a : Fin n) (_ : Spot) := d.uplift a * (1/2048)

theorem upliftOne (a : Fin n) : 1 ≤ d.uplift a := one_le_pow₀ (by norm_num)

theorem extraTest (f : FrameOf) (g : ℤ) (a : Fin n) (z : Spot)
    (time : j+12+d.w.depth+z.1 ≤ 46) :
    rateTest f k (j+12+d.w.depth) g (markedHistory d.A xs k r j) a z (d.extraRate a z) := by
  have vis : Exposed k (j+1+headroom (xs:=xs) a) (markedHistory d.A xs k r j a) := by
    rw [headroom]
    split
    · exact releaseMark d.pattern d.early d.vis a
    exact releaseFresh d.vis (by assumption)
  have h : headroom (xs:=xs) a < 11 := by
    rw [headroom]
    split
    · exact earlyMark d.pattern (latestSpec xs (by assumption : a∈names xs)).1
    decide
  refine (exposedRate (f:=f) (t:=j+12+d.w.depth) (z:=z) (g:=g) vis (by omega) time).trans ?_
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  rw [extraRate,uplift]
  generalize headroom (xs:=xs) a=b
  rw [div_le_iff₀ (by positivity),mul_right_comm,←pow_add]
  have q : (2:ℚ)^11 ≤ (2:ℚ)^(b-d.w.depth+min 11 (j+12+d.w.depth+z.1-(j+1+b))) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem extraBound (S : Finset Spot) (a : ↥S ↪ Fin n) :
    SheetMass.toll d.extraRate a ≤ (∏ i,d.uplift i) * (1/2048:ℚ)^S.card := by
  simp only [SheetMass.toll,extraRate,prod_mul_distrib,prod_const,card_univ,Fintype.card_coe]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [←prod_image a.injective.injOn]
  exact prod_le_prod_of_subset_of_one_le (subset_univ _) (fun i _ => zero_le_one.trans (d.upliftOne i)) (fun i _ _ => d.upliftOne i)
#print axioms extraTest
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

