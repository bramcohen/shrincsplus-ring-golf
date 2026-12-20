import Uniform2754CarrierSlotTest
import Uniform2754CarrierSlotRates
import Uniform2754CarrierSlotSum

/-! Connect simultaneous menu comparisons to the physical marker side
of the factored strip bound. The rank side supplies the initial load. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.CarrierSlot
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Wide.Repair.Hybrid PhysicalRanks Rolling CarrierSupply CarrierAccept
variable {n q f s H : ℕ} {P : Menu} {M : Policies} {z : Lanes n} {p : Census}
  {σ : CarrierAccept.Shape} {m : Mask} {G : _root_.Uniform2754.CarrierSlot.Table}
set_option maxHeartbeats 1800000

def ShortPolicy (P : Menu) := ∀ d a j r g l, stop (P d a) j r g = some l → l ≤ 3

def MenuTests (P : Menu) (q f s H : ℕ) (m : Mask) (G : _root_.Uniform2754.CarrierSlot.Table) :=
  ∀ d ∈ m, ∀ a ≤ H, _root_.Uniform2754.CarrierSlot.Packed.test
    (ruleOf q s d (P d a)) (ticksAt (s+d.val)) (quota s q f d a) (H-a) (G d a) = true

theorem paid_of_tests (last : s+4 ≤ 36) (lim : ShortPolicy P) (tests : MenuTests P q f s H m G) :
    _root_.Uniform2754.CarrierSlot.Paid H (schedule P 4 q f s) G
      _root_.Uniform2754.CarrierSlot.Packed.tag
      (fun w => (_root_.Uniform2754.CarrierSlot.Packed.fee w : ℚ)) m := by
  intro d hd a i fit
  exact _root_.Uniform2754.CarrierSlot.Packed.tested (rule_ticks last q d (P d a))
    (rule_bounded s q d _ (lim d a)) (tests d hd a (by omega)) i (by omega)

theorem slot_quote (last : s+4 ≤ 36) (lim : ShortPolicy (M s (p.b+p.c+p.d)))
    (tests : MenuTests (M s (p.b+p.c+p.d)) q f s H m G)
    (fit : σ.1 + σ.2.1 + (slotIndex σ).1 ≤ H) :
    (∑ a ∈ (fiber (strips 4 q f s M z p σ) m).image slotKey, slotFee a) * 2^(52*m.length) ≤
      _root_.Uniform2754.CarrierSlot.quote G _root_.Uniform2754.CarrierSlot.Packed.tag
        (fun w => (_root_.Uniform2754.CarrierSlot.Packed.fee w : ℚ))
        m (σ.1+σ.2.1) (slotIndex σ) := by
  refine (mul_le_mul_of_nonneg_right (slot_sum m) (by positivity : (0:ℚ) ≤ 2^(52*m.length))).trans ?_
  exact paid_le (schedule_nn _ _ _ _ _) (fun w => Nat.cast_nonneg _) m
    (paid_of_tests last lim tests) _ _ fit

#print axioms slot_quote
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
