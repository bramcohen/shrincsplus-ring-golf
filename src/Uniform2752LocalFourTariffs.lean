import Uniform2752LocalFourCost
import Uniform2754OrdinaryHistoryProbePickBandsTariffs

/-! Statement and proofs; built by the lead before landing.

LocalFour section 4, fifth step: `Tariffs1` is `Tariffs` with the second bound `netPlain1`, `netShift1`
on the boards, and `tariffRow1` is `tariffRow` for it: a tariff of the second bound prices the
whole row, `max 0 (figure … (netPlain1) (netShift1))`, by the averaged price `f`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}
namespace Cohorts
variable {g : H → Status} {r : H → Run}
open PhysicalRanks Assignment Pool.BatchData

def Tariffs1 (u n : ℕ) (d : Fin 4) (m : Mask) (g : H → Status) (r : H → Choice)
    (z : H → Run) (s : Selection) (f : Mask → ℚ) :=
  ∃ A B : Board H,
    (∀ x t a b,EligibleCharts (b:=z) d m x a b →
      netPlain1 u d g r z x t a b ≤ A x t a b ∧ netShift1 u d g r z x t a b ≤ B x t a b) ∧
    ∀ x,atRow n d m r z s A B x ≤ max 0 (f (maskOf 8 (Choice.plain ∘ z) x))

theorem tariffRow1 {u n : ℕ} {d : Fin 4} {m : Mask} {g : H → Status} {r : H → Choice}
    {z : H → Run} {s : Selection} {f : Mask → ℚ} (proof : Tariffs1 u n d m g r z s f) :
    max 0 (figure (r:=r) (b:=z) d n (Ordinary2754.cap n) m s
      (netPlain1 u d g r z) (netShift1 u d g r z)) ≤
        ∑ v : Mask,History2754.coeff 8 (Choice.plain ∘ z) v * max 0 (f v) := by
  apply max_le (sum_nonneg fun _ _ => mul_nonneg (coeffNN ..) (le_max_left ..))
  obtain ⟨A,B,sup,price⟩ := proof
  rw [←History2754.reduce 8 (Choice.plain ∘ z) (fun v => max 0 (f v)),figure]
  apply avgMono
  intro x
  refine le_trans ?_ (price x)
  unfold atRow contest menuFare
  dsimp only
  apply add_le_add
  · apply scoreMono
    intro t
    apply (beginOK _ _ _ _ _ _ _ [0,1,2,3] (by decide)).mono
    intro a ha
    apply (fineOK _ _ _ _ _ _).mono
    intro b hb
    exact (sup x t a b ⟨ha,hb⟩).1
  apply scoreMono
  intro t
  apply (beginOK _ _ _ _ _ _ _ [0,1,2,3] (by decide)).mono
  intro a ha
  apply (fineOK _ _ _ _ _ _).mono
  intro b hb
  exact (sup x t a b ⟨ha,hb⟩).2
#print axioms tariffRow1
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
