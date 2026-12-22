import Uniform2754WarmNumerals
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9
import Uniform2754ChainWarmProofTraceLagWidth
import Uniform2754ChainWarmProofTraceFrameQ9
import Uniform2754ChainWarmProofTraceLagHornerWideBatch9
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


namespace Forward.RoundedRates.Direct.Inverse.Frames.AnyLoad.Small.L9
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
set_option maxHeartbeats 250000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 100000

open EightMenu (key ordered owner8 owned)
open WarmCore.Intake.Light
open Lag.Horner.WideCohort9
set_option maxHeartbeats 450000000
def supplied (k : ℕ) :=
  if k ≤ 9 then
    match k with
    | 0 => (LagTri9.k0.map Prod.snd).sum
    | 1 => (LagTri9.k1.map Prod.snd).sum
    | 2 => (LagTri9.k2.map Prod.snd).sum
    | 3 => (LagTri9.k3.map Prod.snd).sum
    | 4 => (LagTri9.k4.map Prod.snd).sum
    | 5 => (LagTri9.k5.map Prod.snd).sum
    | 6 => (LagTri9.k6.map Prod.snd).sum
    | 7 => (LagTri9.k7.map Prod.snd).sum
    | 8 => (LagTri9.k8.map Prod.snd).sum
    | 9 => (LagTri9.k9.map Prod.snd).sum
    | _ => 0
  else income WarmLoad9.book width9 k

theorem suppliedEq : supplied = income WarmLoad9.book width9 := by
  funext k
  unfold supplied
  by_cases h : k ≤ 9
  · rw [if_pos h]
    change _ = (Lag.cohort 9 k LagTri9.W |>.map Prod.snd).sum
    interval_cases k
    · rw [LagTri9.cohort0] <;> rfl
    · rw [LagTri9.cohort1] <;> rfl
    · rw [LagTri9.cohort2] <;> rfl
    · rw [LagTri9.cohort3] <;> rfl
    · rw [LagTri9.cohort4] <;> rfl
    · rw [LagTri9.cohort5] <;> rfl
    · rw [LagTri9.cohort6] <;> rfl
    · rw [LagTri9.cohort7] <;> rfl
    · rw [LagTri9.cohort8] <;> rfl
    · rw [LagTri9.cohort9] <;> rfl
  rw [if_neg h]

def selector (m : ℕ) : Fin 4 :=
  if m.testBit 0 then 0 else if m.testBit 1 then 1 else if m.testBit 2 then 2 else 3

def compute (d : Fin 4) (k m : ℕ) :=
  menu.sumCost 6 supplied (discarded WarmLoad9.book width9) (table1 d.val) (table2 d.val) k m

def billAt (m k : ℕ) := compute (selector m) k m

/- Each row covers one mask, including the zero entries. The Cash
modules independently check the cached values against the invoice. -/
private def invoices : Array ℕ := warmArray% 150 (fun i =>
  billAt (i / 10 + 1) (i % 10))

def frozen (m k : ℕ) :=
  if 0 < m ∧ m < 16 ∧ k ≤ 9 then invoices.getD ((m-1)*10+k) 0 else 0
