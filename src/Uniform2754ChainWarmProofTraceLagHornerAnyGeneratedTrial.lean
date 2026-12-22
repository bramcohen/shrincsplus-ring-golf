import Uniform2754ChainWarmProofTraceLagHornerAnyGenerated
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}


open Lag.Horner.Choice.Pool (payout)

namespace AnyLoad
namespace Large

namespace Generated
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
open _root_.Uniform2754.Small.Packed (limb)
set_option maxHeartbeats 800000



def code (q B n : ℕ) (v : Mask) (big : Bool) (e : ℕ) :=
  if (maskSlot v).val = 4 then soloValue q B q n 2 big e else
  if (maskSlot v).val = 8 then soloValue q B q n 3 big e else
  stackPrices q q B ceilingDepth
    (fun i => floorDue q (Ordinary2754.cap q) i q)
    (fun i => 8+i.val) (later q big) (lateOffer q big)
    (([0,1,2,3] : List (Fin 4)).filter (fun i => decide (i ∈ v))) e

theorem codeEq (q B n : ℕ) (v : Mask) (big : Bool) (e : ℕ) :
    code q B n v big e = rearValue q B q n v big e := by
  have h : ∀ i : Fin 16,code q B n (masked i) big e = rearValue q B q n (masked i) big e := by
    intro i
    fin_cases i
    · change code q B n (masked 0) big e = rearValue q B q n (masked 0) big e
      unfold code
      rw [show (maskSlot (masked 0)).val = 0 by decide +kernel,show masked 0 = (∅ : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 1) big e = rearValue q B q n (masked 1) big e
      unfold code
      rw [show (maskSlot (masked 1)).val = 1 by decide +kernel,show masked 1 = ({0} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 2) big e = rearValue q B q n (masked 2) big e
      unfold code
      rw [show (maskSlot (masked 2)).val = 2 by decide +kernel,show masked 2 = ({1} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 3) big e = rearValue q B q n (masked 3) big e
      unfold code
      rw [show (maskSlot (masked 3)).val = 3 by decide +kernel,show masked 3 = ({0,1} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 4) big e = rearValue q B q n (masked 4) big e
      unfold code
      rw [show (maskSlot (masked 4)).val = 4 by decide +kernel,show masked 4 = ({2} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 5) big e = rearValue q B q n (masked 5) big e
      unfold code
      rw [show (maskSlot (masked 5)).val = 5 by decide +kernel,show masked 5 = ({0,2} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 6) big e = rearValue q B q n (masked 6) big e
      unfold code
      rw [show (maskSlot (masked 6)).val = 6 by decide +kernel,show masked 6 = ({1,2} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 7) big e = rearValue q B q n (masked 7) big e
      unfold code
      rw [show (maskSlot (masked 7)).val = 7 by decide +kernel,show masked 7 = ({0,1,2} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 8) big e = rearValue q B q n (masked 8) big e
      unfold code
      rw [show (maskSlot (masked 8)).val = 8 by decide +kernel,show masked 8 = ({3} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 9) big e = rearValue q B q n (masked 9) big e
      unfold code
      rw [show (maskSlot (masked 9)).val = 9 by decide +kernel,show masked 9 = ({0,3} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 10) big e = rearValue q B q n (masked 10) big e
      unfold code
      rw [show (maskSlot (masked 10)).val = 10 by decide +kernel,show masked 10 = ({1,3} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 11) big e = rearValue q B q n (masked 11) big e
      unfold code
      rw [show (maskSlot (masked 11)).val = 11 by decide +kernel,show masked 11 = ({0,1,3} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 12) big e = rearValue q B q n (masked 12) big e
      unfold code
      rw [show (maskSlot (masked 12)).val = 12 by decide +kernel,show masked 12 = ({2,3} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 13) big e = rearValue q B q n (masked 13) big e
      unfold code
      rw [show (maskSlot (masked 13)).val = 13 by decide +kernel,show masked 13 = ({0,2,3} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 14) big e = rearValue q B q n (masked 14) big e
      unfold code
      rw [show (maskSlot (masked 14)).val = 14 by decide +kernel,show masked 14 = ({1,2,3} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
    · change code q B n (masked 15) big e = rearValue q B q n (masked 15) big e
      unfold code
      rw [show (maskSlot (masked 15)).val = 15 by decide +kernel,show masked 15 = ({0,1,2,3} : Mask) by decide +kernel]
      simp [rearValue,Wide.History2754.firstLoss,lateStart,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]

  simpa only [maskSlot_ok] using h (maskSlot v)

def fresh (q n : ℕ) (v : Mask) (big : Bool) (s e j : ℕ) :=
  unpack q e s j (fun B => code q B n v big)

theorem freshEq : fresh = right := by
  funext q n v big s e j
  simp only [fresh,right,show ∀ B,code q B n v big = rearValue q B q n v big by
    intro B;funext e;exact codeEq ..]

def computed (q : ℕ) : Rates where
  q := q
  early := (rates q).early
  late := fun big g s e j =>
    (Finset.univ : Finset (Fin 16 × Fin 12)).sup fun x =>
      if rearKey q big (masked x.1) x.2.val s = g ∧
         ((x.1.val = 4 ∨ x.1.val = 8) ∨ x.2.val = 0)
      then fresh q x.2.val (masked x.1) big s e j else 0

theorem computedOk {q : ℕ} (hq : q ≤ 28) : (computed q).valid := by
  unfold computed
  rw [freshEq]
  exact ratesOk hq

#print axioms computedOk
set_option maxHeartbeats 240000000
set_option maxRecDepth 60000
