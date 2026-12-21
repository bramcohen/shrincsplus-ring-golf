import Uniform2754CarrierSlotPackets

/-! Expose the early-visit comparison as a decidable arithmetic test
so packed evaluation can reduce it in the kernel. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.CarrierSlot
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Wide.Repair.Hybrid

def numericRate (s : ℕ) (d : Fin 4) (k : ℕ) : Rate :=
  let v := stampVisit s d k
  ⟨decide (d.val+1+min k 7+1 ≤ 4 ∨ min k 7 = 0), v.fee 1 true, v.fee 1 false⟩

def numericRule (q s : ℕ) (d : Fin 4) (p : Policy) : Rule :=
  ⟨cut s d,capacity s d,numericRate s d,stop p,q⟩

theorem numeric_eq {s : ℕ} (last : s+4 ≤ 36) (q : ℕ) (d : Fin 4) (p : Policy) :
    numericRule q s d p = ruleOf q s d p := by
  have e : numericRate s d = fun k => rateOf (stampVisit s d k) := by
    funext k
    unfold numericRate rateOf
    simp only [stampVisit,dif_pos last]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [Visit.now]
  rw [numericRule,ruleOf,e]

#print axioms numeric_eq
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
