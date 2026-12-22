import Uniform2754LightMatrixSupply
import Uniform2754LightTicketCheck

/-! UNTESTED. Neither the shared row nor the cached rows change the two occupancy columns. The same stock works before tags are chosen. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


def MatrixStock (F : FittedLoad) (q : ℕ) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply) : Prop :=
  ∀ b, 1 ≤ b → b ≤ 6 → (S b).Valid (Event.width i) b q (F.base i (6-b))

def stockTicket (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ)
    (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply) (b : ℕ) : FitMenu.WeightTable :=
  FitMenu.kernelPrice (t.val+1) ((F.markedInputs t tags slots extra b).menus i (6-b))
    (S b).markedTable

theorem MatrixStock.ticket {F : FittedLoad} {q : ℕ} {i : Fin 3} {S : ℕ → FitMenu.MatrixSupply}
    (ok : F.MatrixStock q i S) (t : Fin 28) (size : t.val+1 ≤ q)
    (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ) (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 6)
    (T : FitMenu.WeightTable) :
    TicketCheck (F.markedInputs t tags slots extra b) t b i T
      (F.stockTicket t tags slots extra i S b) := by
  apply Or.inl
  unfold stockTicket
  apply FitMenu.KernelValid.marked
  apply (ok b lo hi).start.transfer size
  intro g _
  by_cases first : b = 1
  · subst b
    exact ⟨rfl, rfl⟩
  · rw [markedInputs, if_neg first]
    exact ⟨rfl, rfl⟩

theorem MatrixStock.amount {F : FittedLoad} {q : ℕ} {i : Fin 3} {S : ℕ → FitMenu.MatrixSupply}
    (ok : F.MatrixStock q i S) (t : Fin 28) (size : t.val+1 ≤ q)
    (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ) (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 6)
    (T : FitMenu.WeightTable) :
    AmountBound (F.markedInputs t tags slots extra b) t b i T
      (F.stockTicket t tags slots extra i S b) := by
  exact (ok.ticket t size tags slots extra b lo hi T).bound

#print axioms MatrixStock.ticket
#print axioms MatrixStock.amount
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
