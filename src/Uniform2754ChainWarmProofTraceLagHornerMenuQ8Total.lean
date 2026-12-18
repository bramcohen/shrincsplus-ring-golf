import Uniform2754ChainWarmProofTraceLagWidth
import Uniform2754ChainWarmProofTraceFrameQ8
import Uniform2754ChainWarmProofTraceLagHornerWideBatch8
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Loop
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


namespace EightMenu
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
set_option maxHeartbeats 250000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 100000
open Forward.RoundedRates
open Forward.RoundedRates.Direct.Inverse
open Forward.RoundedRates.Direct.Inverse.Frames
open WarmCore.Intake.Light
open Lag.Horner.WideCohort8

def supplied (k : ℕ) :=
  if k ≤ 8 then
    match k with
    | 0 => (LagTri8.k0.map Prod.snd).sum
    | 1 => (LagTri8.k1.map Prod.snd).sum
    | 2 => (LagTri8.k2.map Prod.snd).sum
    | 3 => (LagTri8.k3.map Prod.snd).sum
    | 4 => (LagTri8.k4.map Prod.snd).sum
    | 5 => (LagTri8.k5.map Prod.snd).sum
    | 6 => (LagTri8.k6.map Prod.snd).sum
    | 7 => (LagTri8.k7.map Prod.snd).sum
    | 8 => (LagTri8.k8.map Prod.snd).sum
    | _ => 0
  else weight WarmLoad8.book width8 k

theorem suppliedEq : supplied = weight WarmLoad8.book width8 := by
  funext k
  unfold supplied
  by_cases h : k ≤ 8
  · rw [if_pos h]
    change _ = (Lag.cohort 8 k LagTri8.W |>.map Prod.snd).sum
    interval_cases k
    · rw [LagTri8.cohort0] <;> rfl
    · rw [LagTri8.cohort1] <;> rfl
    · rw [LagTri8.cohort2] <;> rfl
    · rw [LagTri8.cohort3] <;> rfl
    · rw [LagTri8.cohort4] <;> rfl
    · rw [LagTri8.cohort5] <;> rfl
    · rw [LagTri8.cohort6] <;> rfl
    · rw [LagTri8.cohort7] <;> rfl
    · rw [LagTri8.cohort8] <;> rfl
  rw [if_neg h]

def compute8 (d : Fin 4) (k m : ℕ) :=
  subtotal supplied (Forward.RoundedRates.Direct.Inverse.Frames.discarded WarmLoad8.book Forward.RoundedRates.Direct.Inverse.Frames.width8)
    (table1 d.val) (table2 d.val) k m

def complete8 (d : Fin 4) :=
  ∑ k ∈ range 9,∑ m ∈ (range 16).filter (owned d.val),compute8 d k m

theorem loadEightVia (g : checkedGroups) (r : Good)
    (h : ∀ d : Fin 4,checkedBills d (table1 d.val) (table2 d.val))
    (values : Fin 4 → ℕ) (x : ℚ)
    (upper : ∀ d,complete8 d ≤ values d)
    (endPrice : Forward.RoundedRates.Direct.Inverse.Frames.entryRate Forward.RoundedRates.Direct.Inverse.Frames.width8 * ((∑ d,values d:ℕ):ℚ) ≤ x) :
    Tight.Witness (2^500) Q8 x :=
  Forward.RoundedRates.Direct.Inverse.Frames.completeLoad WarmLoad8.book Forward.RoundedRates.Direct.Inverse.Frames.width8 5 (fun d => table1 d.val) (fun d => table2 d.val)
    (fun d => ready1 d.val) (fun d => ready2 d.val)
    (by decide) (by decide) (by decide) values x
    (fun d => (totalBound _ _ g (h d) r).trans (by
      have e := upper d
      simp only [complete8,compute8,suppliedEq] at e
      exact e)) endPrice

#print axioms loadEightVia
