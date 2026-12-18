import Uniform2754ChainRadiusProofJointFrontAll22
import Uniform2754ChainRadiusProofJointPacked22Small
import Uniform2754ChainRadiusProofJointPacked22Big
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu
namespace Scalar
namespace Direct

namespace Pilot22Small
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 800000
theorem allFrontPricing (B n c : ℕ) (hn : n ≤ 22) :
    BatchMenu.front n 22 0 c ({0} : Mask) false n B = WarmMini.Pilot22.pay B n := by
  have base : frontLayer n 22 0 ({0} : Mask) false = one := by
    have xs : earlySlots ({0} : Mask) 0 [0,1,2,3] = [] := by decide +kernel
    rw [frontLayer,xs,wordLayer]
  simp only [BatchMenu.front,Pi.add_apply,BatchMenu.first,Bool.false_eq_true,if_false,if_true,
    times,←tableEq,base]
  have cc : c * (2^((0:Fin 4).val+1)-2) = 0 := by simp
  have e : Second.need 22 (Ordinary2754.cap 22) (28+(0:Fin 4).val+1) 512 = 419 := by decide +kernel
  have f : 256 - Wave.window 22 (Ordinary2754.cap 22) (36-(28+(0:Fin 4).val+1)) 256 - 22*2 = 179 := by decide +kernel
  simp only [cc,Nat.sub_zero,e,f]
  have layer : (program 22 0).depth = 521 := rfl
  rw [layer]
  have near := valid0x254 n B 521 419 n (by omega)
  cases n with
  | zero =>
    rw [transfer,mul_zero,add_zero,WarmMini.Pilot22.pay]
    exact near
  | succ n =>
    rw [transfer,WarmMini.Pilot22.pay,←tableEq]
    change table (n+1) B (costs false) (shape false) one 521 254 419 (n+1) +
      WarmMini.coeff * (fee (n+1) B (advanceCost 22 false (anchor 0) n) *
        table (n+1) B (costs true) (shape true) one 521 254 179 n) = _
    rw [near,endPrice,valid1x254 (n+1) B 521 179 n (by omega)]

theorem everyRow (c n j : ℕ) (hn : n ≤ 22) (hj : j ≤ n) :
    initialRows 22 0 c ({0} : Mask) false n 0 j =
      _root_.Uniform2754.Small.Packed.limb (BatchMenu.radix n) (_root_.RadiusMini.Propose.firstValue n) j := by
  have h := _root_.RadiusMini.Propose.firstOK ⟨n,by omega⟩
  change WarmMini.Pilot22.pay 1 n < BatchMenu.radix n ∧
    WarmMini.Pilot22.pay (BatchMenu.radix n) n = _root_.RadiusMini.Propose.firstValue n at h
  rw [frontRead _ _ _ _ _ _ _ hj (by rw [allFrontPricing _ _ _ hn]; exact h.1),
    pull,allFrontPricing _ _ _ hn,h.2,zero_mul,zero_add]

#print axioms everyRow

end Pilot22Small

namespace Pilot22Big
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 800000
theorem allFrontPricing (B n c : ℕ) (hn : n ≤ 22) :
    BatchMenu.front n 22 0 c ({0} : Mask) true n B = WarmMini.Pilot22.pay B n := by
  have base : frontLayer n 22 0 ({0} : Mask) true = one := by
    have xs : earlySlots ({0} : Mask) 0 [0,1,2,3] = [] := by decide +kernel
    rw [frontLayer,xs,wordLayer]
  simp only [BatchMenu.front,Pi.add_apply,BatchMenu.first,Bool.false_eq_true,if_false,if_true,
    times,←tableEq,base]
  have cc : c * (2^((0:Fin 4).val+1)-2) = 0 := by simp
  have e : Second.need 22 (Ordinary2754.cap 22) (28+(0:Fin 4).val+1) 512 = 419 := by decide +kernel
  have f : 256 - Wave.window 22 (Ordinary2754.cap 22) (36-(28+(0:Fin 4).val+1)) 256 - 22*2 = 179 := by decide +kernel
  simp only [cc,Nat.sub_zero,e,f]
  have layer : (program 22 0).depth = 521 := rfl
  rw [layer]
  have near := valid0x254 n B 521 419 n (by omega)
  cases n with
  | zero =>
    rw [transfer,mul_zero,add_zero,WarmMini.Pilot22.pay]
    exact near
  | succ n =>
    rw [transfer,WarmMini.Pilot22.pay,←tableEq]
    change table (n+1) B (costs false) (shape false) one 521 254 419 (n+1) +
      WarmMini.coeff * (fee (n+1) B (advanceCost 22 true (anchor 0) n) *
        table (n+1) B (costs true) (shape true) one 521 254 179 n) = _
    rw [near,endPrice,valid1x254 (n+1) B 521 179 n (by omega)]

theorem everyRow (c n j : ℕ) (hn : n ≤ 22) (hj : j ≤ n) :
    initialRows 22 0 c ({0} : Mask) true n 0 j =
      _root_.Uniform2754.Small.Packed.limb (BatchMenu.radix n) (_root_.RadiusMini.Propose.firstValue n) j := by
  have h := _root_.RadiusMini.Propose.firstOK ⟨n,by omega⟩
  change WarmMini.Pilot22.pay 1 n < BatchMenu.radix n ∧
    WarmMini.Pilot22.pay (BatchMenu.radix n) n = _root_.RadiusMini.Propose.firstValue n at h
  rw [frontRead _ _ _ _ _ _ _ hj (by rw [allFrontPricing _ _ _ hn]; exact h.1),
    pull,allFrontPricing _ _ _ hn,h.2,zero_mul,zero_add]

#print axioms everyRow

end Pilot22Big

