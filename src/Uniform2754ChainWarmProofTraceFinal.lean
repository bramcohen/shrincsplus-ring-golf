import Uniform2754ChainWarmProofTraceTotal
import Uniform2754ChainWarmProofTraceMerge
import Uniform2754ChainWarmProofTraceUsable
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

namespace Bulk
namespace GridInvoice
open Forward.RoundedRates

abbrev WidthPolicy := Fin 28 → Fin 3 → Forward.PolicyRow
abbrev Values := Fin 28 → Forward.Row → ℚ

def finalState (D : Books) (K : WidthPolicy) (i : Fin 28) : Trio :=
  terminalStates (quoteTable D) i (2^192) (K i)

def Accepted (D : Books) (K : WidthPolicy) (Y : Values) :=
  ∀ i : Fin 28, 4 < i.val+1 →
    (∀ s ∈ unionFine (finalState D K i), (∑ d,Forward.RoundedRates.terminal (i.val+1) d (.inl s)) ≤ Y i (.inl s)) ∧
    ∀ l ≤ i.val+1, (∑ d,Forward.RoundedRates.terminal (i.val+1) d (.inr l)) ≤ Y i (.inr l)

def line (D : Books) (K : WidthPolicy) (Y : Values) (i : Fin 28) :=
  if i.val+1 ≤ 4 then 0 else Forward.RoundedRates.account (finalState D K i) i (2^192) (Y i)

def charge (D : Books) (K : WidthPolicy) (Y : Values) :=
  37500834 / 10^9 + ∑ i, line D K Y i

theorem witness {D : Books} (ok : Correct D) {K : WidthPolicy} {Y : Values} (good : Accepted D K Y)
    (i : Fin 28) (hi : 4 < i.val+1) : Tight.Witness (2^500) i (line D K Y i) := by
  rw [line,if_neg (by omega)]
  refine ⟨Forward.Machine.guarded i (fun a _ => K i a),?_⟩
  refine (Forward.RoundedRates.joined (Forward.RoundedRates.usable D ok) i (K i) (scale:=2^192) (by positivity) (by omega)).trans ?_
  have e : Y i = Sum.elim (fun s => Y i (.inl s)) (fun l => Y i (.inr l)) := by
    funext x
    cases x <;> rfl
  rw [e]
  exact mergeCap _ _ (good i hi).1 (good i hi).2

theorem invoice [Fact _root_.Uniform2754.WarmReplay] (now : Current) {E : LossDeck} (due : Due guide E)
    {D : Books} (ok : Correct D) {K : WidthPolicy} {Y : Values} (good : Accepted D K Y) :
    (∑ i : Fin 26,retainedAt i) ≤ charge D K Y + dutyPrice E + 123/1000 := by
  let delta := fun i => line D K Y i - PackedInvoice.reference i
  have zero : ∀ i : Fin 28,i.val+1 ≤ 4 → delta i = 0 := by
    intro i hi
    simp only [delta,line,PackedInvoice.reference,if_pos hi,sub_zero]
  have rest : ∀ i : Fin 28,4 < i.val+1 → Tight.Witness (2^500) i (groupedCaps i+delta i) := by
    intro i hi
    unfold delta PackedInvoice.reference
    rw [if_neg (by omega),add_comm (groupedCaps i),sub_add_cancel]
    exact witness ok good i hi
  refine (afterFour now due delta zero rest).trans (le_of_eq ?_)
  unfold delta charge
  rw [sum_sub_distrib,PackedInvoice.tailSum]
  ring

#print axioms invoice
