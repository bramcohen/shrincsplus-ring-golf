import Uniform2754ChainRadiusProofJointShiftLightFiveGroup
import Uniform2754ChainRadiusProofJointShiftLightFourPaid
import Uniform2754ChainRadiusProofJointShiftLightFiveSeed
import Uniform2754ChainRadiusProofJointShiftLightFiveFlat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

namespace FiveCandidate
def liveLimit : MenuRate
  | 0,0 => 24724 * gridUnit / 10^21
  | 1,0 => 6083 * gridUnit / 10^21
  | 1,1 => 12596583 * gridUnit / 10^21
  | 2,0 => 689 * gridUnit / 10^21
  | 2,1 => 3536085 * gridUnit / 10^21
  | 2,2 => 194852970 * gridUnit / 10^21
  | 3,1 => 560504 * gridUnit / 10^21
  | 3,2 => 51563111 * gridUnit / 10^21
  | 3,3 => 250251333 * gridUnit / 10^21
  | _,_ => 0
def pendingLimit : MenuRate
  | 2,0 => 801 * gridUnit / 10^21
  | 2,1 => 3609859 * gridUnit / 10^21
  | 3,1 => 595509 * gridUnit / 10^21
  | 3,2 => 51625272 * gridUnit / 10^21
  | _,_ => 0
def priceCap : ℕ → ℕ → ℕ → Bool → ℕ
  | 0,0,0,false => 24725
  | 0,0,1,false => 18922343
  | 0,0,2,false => 497015514
  | 0,0,2,true => 10840045
  | 0,0,3,false => 3227905447
  | 0,0,3,true => 755900343
  | 0,1,0,false => 4757960
  | 0,1,1,false => 145428580
  | 0,1,2,false => 1250206842
  | 0,1,2,true => 71031107
  | 0,2,0,false => 44971280
  | 0,2,0,true => 2719624
  | 0,2,1,false => 524869590
  | 0,2,1,true => 73710911
  | 0,3,0,false => 214343469
  | 0,3,0,true => 61312742
  | 1,0,0,false => 790845
  | 1,0,1,false => 23967081
  | 1,0,2,false => 202071565
  | 1,0,2,true => 11838518
  | 1,1,0,false => 6609605
  | 1,1,1,false => 68721740
  | 1,2,0,false => 25189683
  | 1,2,0,true => 3406264
  | 2,0,0,false => 1027573
  | 2,0,1,false => 10599010
  | 2,1,0,false => 3237945
  | 3,0,0,false => 498118
  | _,_,_,_ => 0
def collectedCap (k e l : ℕ) (off : Bool) :=
  priceCap k e l off * (8*23120^(k+e+l+1)*gridUnit)/10^21

def withinCap (k : ℕ) := ∀ e l : Fin 4, k+e.val+l.val≤3 → ∀ off,
    collected liveLimit pendingLimit k e.val l.val off ≤ collectedCap k e.val l.val off

theorem cap0 : withinCap 0 := by unfold withinCap; decide +kernel
theorem cap1 : withinCap 1 := by unfold withinCap; decide +kernel
theorem cap2 : withinCap 2 := by unfold withinCap; decide +kernel

theorem cap3 : withinCap 3 := by unfold withinCap; decide +kernel

theorem collectedLe (k e l : ℕ) (off : Bool) (h : k+e+l≤3) :
    collected liveLimit pendingLimit k e l off ≤ collectedCap k e l off := by
  have ok : withinCap k := by
    have kh : k≤3 := by omega
    interval_cases k
    · exact cap0
    · exact cap1
    · exact cap2
    · exact cap3
  exact ok ⟨e,by omega⟩ ⟨l,by omega⟩ h off

def fewRow (off : Bool) (w : Window) (x : ℕ) :=
  let e := x%6
  let l := x/6
  if w.k+e+l+2 ≤ 5 ∧ w.k+w.x+e+l ≤ 5 then
    rowWeight 5 16 w x * collectedCap w.k e l off
  else 0

def fewPrice (off : Bool) (w : Window) :=
  let f := fewRow off w
  f 0 + (f 1 + (f 2 + (f 3 + (f 6 + (f 7 + (f 8 + (f 12 + (f 13 + f 18))))))))

theorem fewLe (off : Bool) (w : Window) :
    rowCharge 5 liveLimit pendingLimit off w ≤ fewPrice off w := by
  unfold rowCharge
  rw [sumTo_eq]
  refine le_trans (b:=∑ x ∈ range 36,fewRow off w x) (sum_le_sum fun x _ => ?_) ?_
  · unfold collectRow fewRow
    dsimp only
    split
    · exact Nat.mul_le_mul_left _ (collectedLe _ _ _ _ (by omega))
    exact le_rfl
  have sub : ({0,1,2,3,6,7,8,12,13,18} : Finset ℕ) ⊆ range 36 := by decide
  rw [← sum_subset sub (f:=fewRow off w) (by
    intro x _ h
    simp only [mem_insert,mem_singleton] at h
    unfold fewRow
    dsimp only
    rw [if_neg (by omega)])]
  simp [fewPrice,add_assoc]

#print axioms fewLe



end FiveCandidate
end Later
end Reuse
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

namespace FiveCandidate

def passedLive (c s : ℕ) :=
  ∀ A : Fin (5-c+1),menuPrice 5 0 (5-c) s A.val flatLive5 ≤ liveLimit c s
def passedDue (c s : ℕ) :=
  ∀ A : Fin (5-c+1),menuPrice 5 1 (5-c) s A.val flatPend5 ≤ pendingLimit c s
end FiveCandidate
end Later
end Reuse
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

namespace FiveCandidate
def endCell (k : ℕ) (off : Bool) :=
  ∀ x y z : Fin 6, ∀ ty tz : Fin 4,
    k+x.val+y.val+z.val ≤ 5 → (y.val=0 → ty.val=0) → (z.val=0 → tz.val=0) →
    fewPrice off ⟨k,x,y,z,0,ty,tz⟩ ≤ fiveSeed off k

theorem closed00 : endCell 0 false := by unfold endCell;decide +kernel
theorem closed01 : endCell 0 true := by unfold endCell;decide +kernel
theorem closed10 : endCell 1 false := by unfold endCell;decide +kernel
theorem closed11 : endCell 1 true := by unfold endCell;decide +kernel
theorem closed20 : endCell 2 false := by unfold endCell;decide +kernel
theorem closed21 : endCell 2 true := by unfold endCell;decide +kernel

theorem closed30 : endCell 3 false := by unfold endCell;decide +kernel
theorem closed31 : endCell 3 true := by unfold endCell;decide +kernel

theorem fiveEntry : ReadyEnd 5 liveLimit pendingLimit fiveSeed := by
  intro off w hw
  by_cases h : w.k<4
  · have eq : endCell w.k off := by
      generalize w.k=k at h ⊢
      interval_cases k <;> cases off
      · exact closed00
      · exact closed01
      · exact closed10
      · exact closed11
      · exact closed20
      · exact closed21
      · exact closed30
      · exact closed31
    unfold tagged valid at hw
    refine (fewLe off w).trans ?_
    exact eq ⟨w.x,by omega⟩ ⟨w.y,by omega⟩ ⟨w.z,by omega⟩ ⟨w.ty,by omega⟩ ⟨w.tz,by omega⟩
      hw.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2
  unfold rowCharge
  rw [sumTo_eq]
  refine le_trans (b:=0) (le_of_eq (sum_eq_zero fun x _ => ?_)) (Nat.zero_le _)
  unfold collectRow
  dsimp only
  rw [if_neg (by omega)]

#print axioms fiveEntry
end FiveCandidate
end Later
end Reuse
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

namespace FiveCandidate
theorem billLive30 : passedLive 3 0 := by
  unfold passedLive
  decide +kernel
#print axioms billLive30

theorem billLive31 : passedLive 3 1 := by
  unfold passedLive
  decide +kernel
#print axioms billLive31

theorem billLive32 : passedLive 3 2 := by
  unfold passedLive
  decide +kernel
#print axioms billLive32

theorem billLive33 : passedLive 3 3 := by
  unfold passedLive
  decide +kernel
#print axioms billLive33

end FiveCandidate
end Later
end Reuse
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

namespace FiveCandidate
theorem billLive20 : passedLive 2 0 := by
  unfold passedLive
  decide +kernel
#print axioms billLive20

theorem billLive21 : passedLive 2 1 := by
  unfold passedLive
  decide +kernel
#print axioms billLive21

theorem billLive22 : passedLive 2 2 := by
  unfold passedLive
  decide +kernel
#print axioms billLive22

end FiveCandidate
end Later
end Reuse
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

namespace FiveCandidate
theorem billLive10 : passedLive 1 0 := by
  unfold passedLive
  decide +kernel
#print axioms billLive10

theorem billLive11 : passedLive 1 1 := by
  unfold passedLive
  decide +kernel
#print axioms billLive11

end FiveCandidate
end Later
end Reuse
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

namespace FiveCandidate
theorem billLive00 : passedLive 0 0 := by
  unfold passedLive
  decide +kernel
#print axioms billLive00

end FiveCandidate
end Later
end Reuse
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

namespace FiveCandidate
theorem billDue30 : passedDue 3 0 := by
  unfold passedDue
  decide +kernel
#print axioms billDue30

theorem billDue31 : passedDue 3 1 := by
  unfold passedDue
  decide +kernel
#print axioms billDue31

theorem billDue32 : passedDue 3 2 := by
  unfold passedDue
  decide +kernel
#print axioms billDue32

end FiveCandidate
end Later
end Reuse
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

namespace FiveCandidate
theorem billDue20 : passedDue 2 0 := by
  unfold passedDue
  decide +kernel
#print axioms billDue20

theorem billDue21 : passedDue 2 1 := by
  unfold passedDue
  decide +kernel
#print axioms billDue21

end FiveCandidate
end Later
end Reuse
end

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

namespace FiveCandidate

theorem fiveMenus (F : FrontFivePending) (G : RearFivePending) :
    SmallMenus 5 liveLimit pendingLimit := by
  refine ⟨by decide,by decide,fun d b m r h => frontFive r d b m h,?_,?_⟩
  · intro d w s m hm hs hx hw
    refine (menuPriceBound w (liveFlat5 d _ m hm) (frontFive 0 d _ m (by omega))
      s (by omega) (by omega) (by decide)).trans ?_
    have paid : passedLive w.k s := by
      generalize w.k=c at hs hw ⊢
      have hc : c≤3 := by omega
      interval_cases c <;> interval_cases s
      · exact billLive00
      · exact billLive10
      · exact billLive11
      · exact billLive20
      · exact billLive21
      · exact billLive22
      · exact billLive30
      · exact billLive31
      · exact billLive32
      · exact billLive33

    exact paid ⟨w.x,by omega⟩
  intro d w s m hm hs hx hw hl
  refine (menuPriceBound w (dueFlat5 d _ m hm (by omega) F G) (frontFive 1 d _ m (by omega))
    s hs (by omega) (by decide)).trans ?_
  have paid : passedDue w.k s := by
    generalize w.k=c at hs hw hl ⊢
    have hc : c≤3 := by omega
    have hu : s≤c-1 := by omega
    interval_cases c <;> interval_cases s
    · exact billDue20
    · exact billDue21
    · exact billDue30
    · exact billDue31
    · exact billDue32

  exact paid ⟨w.x,by omega⟩
#print axioms fiveMenus
end FiveCandidate
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
