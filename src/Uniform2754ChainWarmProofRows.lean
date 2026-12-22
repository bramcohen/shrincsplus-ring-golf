import Uniform2754ChainWarmProofInvoice
import Uniform2754ChainRimWarmShared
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

open PhysicalSum.ChainRim.Temperature (Current)

/-- Width, digit, prefix step, marked state. The load is fixed by each row. -/
abbrev Local := Fin 3 → Fin 4 → ℕ → Marked → Bool

def localCharge (unit : ℕ) (i : Fin 28) (K : Local) :=
  charge (scheduled unit (fun a _ => K a)) i

def Witness (unit : ℕ) (i : Fin 28) (price : ℚ) : Prop :=
  ∃ K : Local, localCharge unit i K ≤ price

theorem glue {unit : ℕ} {y : Fin 28 → ℚ}
    (ok : ∀ i : Fin 28,3 ≤ i.val+1 → Witness unit i (y i)) :
    ∃ keep : Policy, ∀ i : Fin 28,3 ≤ i.val+1 → charge (scheduled unit keep) i ≤ y i := by
  have full : ∀ i : Fin 28,∃ K : Local,3 ≤ i.val+1 → localCharge unit i K ≤ y i := by
    intro i
    by_cases hi : 3 ≤ i.val+1
    · obtain ⟨K,h⟩ := ok i hi
      exact ⟨K,fun _ => h⟩
    exact ⟨fun _ _ _ _ => false, fun bad => (hi bad).elim⟩
  choose K paid using full
  let keep : Policy := fun a n => if h : n-1 < 28 then K ⟨n-1,h⟩ a else fun _ _ _ => false
  refine ⟨keep,fun i hi => ?_⟩
  have same : ∀ a, keep a (i.val+1) = K i a := by
    intro a
    simp [keep]
  have bound := paid i hi
  unfold localCharge charge planRate scheduled at bound
  unfold charge planRate scheduled
  simp only [same]
  exact bound

/-- Record signed differences from planning ceilings. Negative differences are allowed. -/
def slippage (delta : Fin 28 → ℚ) := (∑ i,delta i) - 1019366/10^9

theorem signedInvoice [Fact _root_.Uniform2754.WarmReplay] (now : Current) {unit : ℕ} (hu : 0<unit)
    (delta : Fin 28 → ℚ) (zero : ∀ i : Fin 28,i.val+1 ≤ 2 → delta i = 0)
    (ok : ∀ i : Fin 28, 3 ≤ i.val+1 → Witness unit i (cap i + delta i))
    {E : LossDeck} (due : Due guide E) :
    (∑ i : Fin 26,retainedAt i) ≤ 920097/1000 + slippage delta + dutyPrice E + 123/1000 := by
  obtain ⟨keep,h⟩ := glue (y:=fun i => cap i + delta i) ok
  refine (sharedInvoice now hu (covers hu keep) due).trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [total]
  refine le_trans (b:=∑ i,(cap i+delta i)) ?_ ?_
  · apply sum_le_sum
    intro i _
    by_cases hi : i.val+1 ≤ 2
    · simp only [charge,planRate,if_pos hi,mul_zero,sum_const_zero,zero_mul,zero i hi,add_zero]
      unfold cap
      positivity
    exact h i (by omega)
  · rw [sum_add_distrib,capSum,slippage]
    exact le_of_eq (by ring)

#print axioms signedInvoice
