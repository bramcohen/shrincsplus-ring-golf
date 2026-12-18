import Uniform2754ChainWarmProofTracePackedWitness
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

namespace Forward.RoundedRates.Send

namespace Shared
abbrev Eval := Ticket → Mask → Mask → ℚ
variable {α : Type} (S : Finset α) (w : α → ℚ) (g : α → Eval)

def mix : Eval := fun e m v => ∑ i ∈ S,w i * g i e m v

theorem purchaseMix (q k : ℕ) (d : Fin 4) (m : Mask) (j : ℕ) (r : Marked) :
    purchase q k d m j r (mix S w g) =
       ∑ i ∈ S, w i * purchase q k d m j r (g i) := by
  simp only [purchase,shift,mix,mul_sum]
  rw [sum_comm (s:=S)]
  apply sum_congr rfl
  intro v _
  rw [sum_comm (s:=S)]
  apply sum_congr rfl
  intro x _
  split
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    exact mul_left_comm .. 
  simp

theorem collectMix (q k : ℕ) (d : Fin 4) (A : PairCharges) (s : Marked) :
    Send.collect q k d A s (mix S w g) =
      ∑ i ∈ S,w i * Send.collect q k d A s (g i) := by
  simp only [Send.collect,shift,purchaseMix]
  simp only [mul_sum]
  rw [sum_comm (s:=S)]
  apply sum_congr rfl
  intro m _
  rw [sum_comm (s:=S)]
  apply sum_congr rfl
  intro x _
  split
  · simp only [mul_sum]
    rw [sum_comm (s:=S)]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  simp

#print axioms collectMix
end Shared
end Forward.RoundedRates.Send

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Shared
variable {i : Fin 28}

def evaluate (T : Frames i) (d : Fin 4) (f : Send.Shared.Eval) :=
  ∑ s ∈ live T, keptMass T s *
    Send.collect (i.val+1) 26 d (Send.midPrice Bulk.Capped.grid.m) s f

theorem evaluateMix (T : Frames i) (d : Fin 4)
    {α : Type} (S : Finset α) (w : α → ℚ) (g : α → Send.Shared.Eval) :
    evaluate T d (Send.Shared.mix S w g) =
      ∑ j ∈ S, w j * evaluate T d (g j) := by
  simp only [evaluate,collectMix,mul_sum]
  rw [sum_comm (s:=S)]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro j _
  exact mul_left_comm ..

#print axioms evaluateMix
