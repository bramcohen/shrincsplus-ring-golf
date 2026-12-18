import Uniform2754ChainRadiusProofJointShiftLightSmallMenus
import Uniform2754ChainRadiusProofJointShiftLightFourSeed
import Uniform2754ChainRadiusProofJointShiftLightFourPrices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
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
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ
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

def collectRow (q : ℕ) (X Y : MenuRate) (off : Bool) (w : Window) (x : ℕ) :=
  let e := x%(q+1)
  let l := x/(q+1)
  if w.k+e+l+2 ≤ q ∧ w.k+w.x+e+l ≤ q then
    rowWeight q 16 w x * collected X Y w.k e l off
  else 0

theorem collectBound {q : ℕ} {X Y : MenuRate} (ok : SmallMenus q X Y)
    (i : Fin 3) (d : Fin 4) (h j : Bool) (w : Window) (x : ℕ) :
    rowWeight q (Event.width i) w x * contracted 5 gridUnit i q d h j w (x%(q+1)) (x/(q+1))
      ≤ collectRow q X Y (h || j) w x := by
  unfold collectRow
  dsimp only
  by_cases hw : w.k+w.x+x%(q+1)+x/(q+1) ≤ q
  · refine (Nat.mul_le_mul_left _ (smallCollection ok i d h j w _ _ hw)).trans ?_
    split
    · next hc =>
      rw [if_pos ⟨hc,hw⟩]
      exact le_rfl
    rw [mul_zero];exact Nat.zero_le _
  have z : rowWeight q (Event.width i) w x=0 := if_neg hw
  rw [z,zero_mul]
  exact Nat.zero_le _

def rowCharge (q : ℕ) (X Y : MenuRate) (off : Bool) (w : Window) :=
  sumTo (collectRow q X Y off w) ((q+1)^2)

def ReadyEnd (q : ℕ) (X Y : MenuRate) (V : CountFee) :=
  ∀ off w, tagged q w → rowCharge q X Y off w ≤ V off w.k

def firstPrice (V : CountFee) (s : Marked) :=
  V true (Paired.Duty.start s).k

theorem readyInvoice {q : ℕ} {X Y : MenuRate} {V : CountFee} (ok : SmallMenus q X Y)
    (cert : ReadyEnd q X Y V)
    (i : Fin 3) (W : Counter) (eq : W 0 = V)
    (steps : ∀ m < 6, CountChecked (Event.width i) (6-m) q (W m) (W (m+1))) :
    SmallOK q i W (firstPrice V) := by
  have bound (d : Fin 4) (h j : Bool) (w : Window) (hw : tagged q w) :
      actualCharge q i d h j w ≤ V (h || j) w.k := by
    refine le_trans ?_ (cert (h || j) w hw)
    unfold rowCharge actualCharge fast
    rw [sumTo_eq]
    exact sum_le_sum fun x _ => collectBound ok i d h j w x
  refine ⟨ok.low,ok.high,?_,?_,steps⟩
  · intro d h w hw
    rw [eq]
    simpa only [Bool.or_false] using bound d h false w hw
  intro d s hs
  apply bound d false true
  have a := (memUniverse s q).mp hs
  simp [tagged,valid,Paired.Duty.start,Sound,Counts.size] at a ⊢
  omega

#print axioms readyInvoice

def pendingLimit (_ s : ℕ) := if s=0 then 0 else gridUnit * 5 / 10^16

def liveCap : ℕ → ℕ → ℕ → ℕ
  | 0,0,0 => 451
  | 0,0,1 => 407551
  | 0,0,2 => 25965001
  | 0,1,0 => 119438
  | 0,1,1 => 14861251
  | 0,2,0 => 5775515
  | 1,0,0 => 19843
  | 1,0,1 => 2435427
  | 1,1,0 => 900402
  | 2,0,0 => 140703
  | _,_,_ => 0

def collectedCap (k e l : ℕ) (off : Bool) :=
  let x := if off then (0:ℕ) else liveCap k e l
  let y := if e+l=2 then if e=0 then 150000 else if e=2 then 37500 else 0 else 0
  (x+y) * (8*23120^(k+e+l+1)*gridUnit)/10^20

def withinCap (k : ℕ) := ∀ e l : Fin 3, k+e.val+l.val≤2 → ∀ off,
    collected liveLimit pendingLimit k e.val l.val off ≤ collectedCap k e.val l.val off

theorem cap0 : withinCap 0 := by unfold withinCap; decide +kernel
theorem cap1 : withinCap 1 := by unfold withinCap; decide +kernel
theorem cap2 : withinCap 2 := by unfold withinCap; decide +kernel

theorem collectedLe (k e l : ℕ) (off : Bool) (h : k+e+l≤2) :
    collected liveLimit pendingLimit k e l off ≤ collectedCap k e l off := by
  have ok : withinCap k := by
    have kh : k≤2 := by omega
    interval_cases k
    · exact cap0
    · exact cap1
    · exact cap2
  exact ok ⟨e,by omega⟩ ⟨l,by omega⟩ h off

def fewRow (off : Bool) (w : Window) (x : ℕ) :=
  let e := x%5
  let l := x/5
  if w.k+e+l+2 ≤ 4 ∧ w.k+w.x+e+l ≤ 4 then
    rowWeight 4 16 w x * collectedCap w.k e l off
  else 0

def fewPrice (off : Bool) (w : Window) :=
  let f := fewRow off w
  f 0 + (f 1 + (f 2 + (f 5 + (f 6 + f 10))))

theorem fewLe (off : Bool) (w : Window) :
    rowCharge 4 liveLimit pendingLimit off w ≤ fewPrice off w := by
  unfold rowCharge
  rw [sumTo_eq]
  refine le_trans (b:=∑ x ∈ range 25,fewRow off w x) (sum_le_sum fun x _ => ?_) ?_
  · unfold collectRow fewRow
    dsimp only
    split
    · exact Nat.mul_le_mul_left _ (collectedLe _ _ _ _ (by omega))
    exact le_rfl
  have sub : ({0,1,2,5,6,10} : Finset ℕ) ⊆ range 25 := by decide
  rw [← sum_subset sub (f:=fewRow off w) (by
    intro x _ h
    simp only [mem_insert,mem_singleton] at h
    unfold fewRow
    dsimp only
    rw [if_neg (by omega)])]
  simp [fewPrice,add_assoc]

#print axioms fewLe



def endCell (k : ℕ) (off : Bool) :=
  ∀ x y z : Fin 5, ∀ ty tz : Fin 4,
    k+x.val+y.val+z.val ≤ 4 → (y.val=0 → ty.val=0) → (z.val=0 → tz.val=0) →
    fewPrice off ⟨k,x,y,z,0,ty,tz⟩ ≤ fourSeed off k

theorem closed00 : endCell 0 false := by unfold endCell;decide +kernel
theorem closed01 : endCell 0 true := by unfold endCell;decide +kernel
theorem closed10 : endCell 1 false := by unfold endCell;decide +kernel
theorem closed11 : endCell 1 true := by unfold endCell;decide +kernel
theorem closed20 : endCell 2 false := by unfold endCell;decide +kernel
theorem closed21 : endCell 2 true := by unfold endCell;decide +kernel

theorem fourEntry : ReadyEnd 4 liveLimit pendingLimit fourSeed := by
  intro off w hw
  by_cases h : w.k<3
  · have eq : endCell w.k off := by
      generalize w.k=k at h ⊢
      interval_cases k <;> cases off
      · exact closed00
      · exact closed01
      · exact closed10
      · exact closed11
      · exact closed20
      · exact closed21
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

#print axioms fourEntry
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

