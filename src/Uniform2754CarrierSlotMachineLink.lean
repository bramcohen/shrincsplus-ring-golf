import Uniform2754CarrierSlotMachine
import Uniform2754CarrierSlotCompute
import Uniform2754CarrierSlotRates
import Uniform2754CarrierSlotBridge

/-! Pass the lightweight arithmetic slot certificate to the actual
physical rule with its wave quota. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.CarrierSlot
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Wide.Repair.Hybrid
set_option maxHeartbeats 2400000

theorem rate_machine {s : ℕ} (last : s+4 ≤ 36) (d : Fin 4) (k : ℕ) :
    Machine.rate s d.val k = numericRate s d k := by
  have eq := tariff_ticks ⟨s+d.val,by omega⟩ ⟨min k 7,by omega⟩
  have used : ((ticksAt (s+d.val) (min k 7)).used : ℚ) / 512 =
      Wide.Repair.tariff (s+d.val) (min k 7) 1 true :=
    (div_eq_iff (by norm_num : (512:ℚ) ≠ 0)).mpr eq.2.symm
  simp only [Machine.rate,numericRate,stampVisit,dif_pos last,Visit.fee,Visit.date]
  rw [show Machine.ticks = ticksAt from rfl]
  rw [used,eq.1]

theorem rule_machine {s : ℕ} (last : s+4 ≤ 36) (q : ℕ) (d : Fin 4) (p : Policy) :
    Machine.rule q s d.val p = ruleOf q s d p := by
  rw [← numeric_eq last,Machine.rule,numericRule,funext (rate_machine last d)]
  rfl

theorem test_machine {q f s H : ℕ} {d : Fin 4} {p : Policy} {w : ℕ → List ℕ}
    (last : s+4 ≤ 36) (ok : Machine.Certified q s d.val (quota s q f d 0) H p w)
    (a : ℕ) (ha : a ≤ H) :
    _root_.Uniform2754.CarrierSlot.Packed.test (ruleOf q s d p) (ticksAt (s+d.val))
      (quota s q f d a) (H-a) (w a) = true := by
  have e : Machine.goal s d.val (quota s q f d 0) a = quota s q f d a := by
    simp only [Machine.goal,quota,zero_mul,Nat.sub_zero]
    rfl
  have h := ok a ha
  rw [rule_machine last,e] at h
  exact h

#print axioms test_machine
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
