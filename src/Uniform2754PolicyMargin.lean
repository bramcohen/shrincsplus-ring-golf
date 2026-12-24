import Uniform2754PolicyMixed
import Uniform2754MarginDefs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Uniform2754
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 65000
/-- Scaled comparison for the two substituted loads only. -/
theorem directPrice :
    Uniform2754.scale * (tableCost (earlyPrice false) * 10^6) ≤ 1406857192/10^5 ∧
    44768437/10^5 ≤ Uniform2754.scale * ((tableCost (literalPrice false) - tableCost (earlyPrice false)) * 10^6) := by
  decide +kernel
theorem meanPrice :
    Uniform2754.scale * (tableCost (earlyPrice true) * 10^6) ≤ 3107874138/10^5 := by decide +kernel

def within (p l d v t spare : ℚ) :=
  Uniform2754.scale * (tableCost (quoteOwners mixedPlan) * 10^6) + p + l + Uniform2754.scale + d + v + t + Uniform2754.dust + Uniform2754.pad + spare ≤ 22400 ∧
  Uniform2754.scale * (tableCost (quoteFirst mixedPlan) * 10^6) + p + l ≤ 40000 ∧
  d + v + t + Uniform2754.dust + Uniform2754.pad ≤ 3200

/-- With these inputs, the direct table absorbs arbitrary extra charges on the
five remaining rows up to the indicated total, including concentrated overruns. -/
theorem reserve (s17 : SizeBundle 17) (s18 : SizeBundle 18) (v17 : Values 16) (v18 : Values 17)
    {a b c e f : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : a+b+c+e+f ≤ 140833386/10^5) :
    within (2510+a) (3089+b) (1136+c) (86+e) (101+f) (140833386/10^5-(a+b+c+e+f)) := by
  obtain ⟨_,hm,hd⟩ := mixed s17 s18 v17 v18
  have paid := directPrice.1
  have first := meanPrice
  unfold within Uniform2754.dust Uniform2754.pad
  unfold Uniform2754.scale at paid first ⊢
  refine ⟨?_,?_,?_⟩
  · linarith only [hd,paid]
  · linarith only [hm,first,h,hc,he,hf]
  · linarith only [h,ha,hb]

theorem fifthAndFrozen (s17 : SizeBundle 17) (s18 : SizeBundle 18) (v17 : Values 16) (v18 : Values 17) :
    within 2510 3089 1136 86 101 (140833386/10^5) ∧ within 2706 3631 1676 86 184 (4733386/10^5) := by
  constructor
  · simpa using reserve s17 s18 v17 v18 (a:=0) (b:=0) (c:=0) (e:=0) (f:=0)
      le_rfl le_rfl le_rfl le_rfl le_rfl (by norm_num)
  have t := reserve s17 s18 v17 v18 (a:=196) (b:=542) (c:=540) (e:=0) (f:=83)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  norm_num at t ⊢
  exact t
#print axioms fifthAndFrozen
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
