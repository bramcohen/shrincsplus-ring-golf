import Uniform2754ChainRadiusProofJointJoined22
import Uniform2754ChainWarmProofJoinRows
import Uniform2754ChainRadiusProofJointNeck22Sum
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
theorem frontBasic (L B n c : ℕ) (hn : n ≤ 8) :
    BatchMenu.front L 22 0 c (∅ : Mask) false n B = WarmMini.Pilot22.pay B n := by
  have base : frontLayer L 22 0 (∅ : Mask) false = one := by
    have xs : earlySlots (∅ : Mask) 0 [0,1,2,3] = [] := by decide +kernel
    rw [frontLayer,xs,wordLayer]
  simp only [BatchMenu.front,Pi.add_apply,BatchMenu.first,Bool.false_eq_true,if_false,if_true,
    times,←tableEq,base]
  have cc : c * (2^((0:Fin 4).val+1)-2) = 0 := by simp
  have e : Second.need 22 (Ordinary2754.cap 22) (28+(0:Fin 4).val+1) 512 = 419 := by decide +kernel
  have f : 256 - Wave.window 22 (Ordinary2754.cap 22) (36-(28+(0:Fin 4).val+1)) 256 - 22*2 = 179 := by decide +kernel
  simp only [cc,Nat.sub_zero,e,f]
  have layer : (program 22 0).depth = 521 := rfl
  rw [layer]
  have near := valid0x254 L B 521 419 n (by omega)
  cases n with
  | zero =>
    rw [transfer,mul_zero,add_zero,WarmMini.Pilot22.pay]
    exact near
  | succ n =>
    rw [transfer,WarmMini.Pilot22.pay,←tableEq]
    change table L B (costs false) (shape false) one 521 254 419 (n+1) +
      WarmMini.coeff * (fee L B (advanceCost 22 false (anchor 0) n) *
        table L B (costs true) (shape true) one 521 254 179 n) = _
    rw [near,endPrice,valid1x254 L B 521 179 n (by omega)]

end Pilot22Small
namespace Pilot22Big
theorem frontBasic (L B n c : ℕ) (hn : n ≤ 8) :
    BatchMenu.front L 22 0 c (∅ : Mask) true n B = WarmMini.Pilot22.pay B n := by
  have base : frontLayer L 22 0 (∅ : Mask) true = one := by
    have xs : earlySlots (∅ : Mask) 0 [0,1,2,3] = [] := by decide +kernel
    rw [frontLayer,xs,wordLayer]
  simp only [BatchMenu.front,Pi.add_apply,BatchMenu.first,Bool.false_eq_true,if_false,if_true,
    times,←tableEq,base]
  have cc : c * (2^((0:Fin 4).val+1)-2) = 0 := by simp
  have e : Second.need 22 (Ordinary2754.cap 22) (28+(0:Fin 4).val+1) 512 = 419 := by decide +kernel
  have f : 256 - Wave.window 22 (Ordinary2754.cap 22) (36-(28+(0:Fin 4).val+1)) 256 - 22*2 = 179 := by decide +kernel
  simp only [cc,Nat.sub_zero,e,f]
  have layer : (program 22 0).depth = 521 := rfl
  rw [layer]
  have near := valid0x254 L B 521 419 n (by omega)
  cases n with
  | zero =>
    rw [transfer,mul_zero,add_zero,WarmMini.Pilot22.pay]
    exact near
  | succ n =>
    rw [transfer,WarmMini.Pilot22.pay,←tableEq]
    change table L B (costs false) (shape false) one 521 254 419 (n+1) +
      WarmMini.coeff * (fee L B (advanceCost 22 true (anchor 0) n) *
        table L B (costs true) (shape true) one 521 254 179 n) = _
    rw [near,endPrice,valid1x254 L B 521 179 n (by omega)]

end Pilot22Big

namespace Twist22
open WarmMini.Neck22 Join
theorem sumEq (f : ℕ → ℕ) (n : ℕ) : rollSum f n = ∑ i ∈ range n,f i := by
  induction n with
  | zero => simp [rollSum]
  | succ n ih => rw [rollSum,ih,sum_range_succ]

theorem twistEq {n B : ℕ} {x y : Stream} {a b : ℕ → ℕ}
    (p : ∀ i ≤ n, x i B = a i) (q : ∀ i ≤ n, y i B = b i) :
    foldPair x y y n B = twist a b n := by
  unfold Join.foldPair WarmMini.Neck22.twist
  rw [p _ (Nat.zero_le n),q _ le_rfl,sumEq]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [p _ (by omega),q _ hi.le]

theorem frontBasic (L B n c : ℕ) (big : Bool) (hn : n ≤ 8) :
    BatchMenu.front L 22 0 c (∅ : Mask) big n B = WarmMini.Pilot22.pay B n := by
  cases big
  · exact Pilot22Small.frontBasic L B n c hn
  exact Pilot22Big.frontBasic L B n c hn

theorem checked (n : Fin 9) : law n.val := by
  fin_cases n
  exact c0
  exact c1
  exact c2
  exact c3
  exact c4
  exact c5
  exact c6
  exact c7
  exact c8
#print axioms frontBasic
