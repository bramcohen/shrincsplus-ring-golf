import MomentPrice
namespace Short2755.Primary.RootGame.Moment
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500
set_option exponentiation.threshold 10000
variable {I J : Type} [Fintype I] [Fintype J] (μ : Law I) (b : ℚ) (x : J → I → ℚ)
def lit (j : J) (i : I) := cut b (x j i) / 2^127
def rest (i : I) := ∑ j, (x j i - cut b (x j i))/2^127
def bill (i : I) := ∑ j, fee b (x j i)
def shift (m : ℚ) := (m^2/10^6+(m-base+b)^2)/(4*b)
theorem exactBill (hb : 0 < b) :
  diagonal μ (lit b x)/(4*(b/2^127)) + μ.ev (rest b x) = μ.ev (bill b x)/2^127 := by
 unfold diagonal
 rw [←interchange,←RootGame.div,←RootGame.add,←RootGame.div]
 apply congrArg μ.ev
 funext i
 unfold rest bill lit
 rw [sum_div,←sum_add_distrib,sum_div]
 apply sum_congr rfl
 intro j _
 unfold fee
 field_simp
 ring
omit [Fintype I] in
theorem cover (mx other : I → ℚ) (z : ℚ)
  (h : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i) (i : I) :
  mx i ≤ max Alt131.c (sumAt (lit b x) i) + (rest b x i + z/2^127 + other i) := by
 have nn : 0 ≤ rest b x i :=
  sum_nonneg fun j _ => div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (by norm_num)
 have e : sumAt (lit b x) i + rest b x i = (∑ j, x j i)/2^127 := by
  simp only [sumAt,lit,rest,←sum_div,←add_div,sum_sub_distrib,add_sub_cancel]
 apply (h i).trans
 have le : max Alt131.c ((∑ j, x j i)/2^127) ≤ max Alt131.c (sumAt (lit b x) i) + rest b x i := by
  rw [← e]
  exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right nn))
   (add_le_add (le_max_right _ _) le_rfl)
 linarith only [le]
#print axioms exactBill
end
end Short2755.Primary.RootGame.Moment
