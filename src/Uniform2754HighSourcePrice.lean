import Uniform2754HighSourceSelection
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable {n : ℕ} {P : Bucket n → Prop} {s : Boxes n}

def priceBoxes (s : Boxes n) := ∑ H ∈ s, ∏ a, probability (H a)

theorem exactFamily.total (p : exactFamily s P) : probability P = priceBoxes s := by
  have e (b : Bucket n) : Masks.ind (P b) = ∑ H ∈ s, Masks.ind (history H b) := by
    by_cases f : P b
    · obtain ⟨H,m,u⟩ := (p.1 b).mp f
      rw [sum_eq_single H]
      · simp only [Masks.ind,if_pos f,if_pos u]
      · intro J d j
        exact if_neg (fun v => j (p.2 b J H d m v u))
      · exact fun d => (d m).elim
    rw [show Masks.ind (P b)=0 from if_neg f]
    exact (sum_eq_zero (fun H m => if_neg (fun h => f ((p.1 b).mpr ⟨H,m,h⟩)))).symm
  unfold priceBoxes
  simp_rw [←historyProb]
  unfold probability avg
  simp_rw [e]
  rw [sum_comm,Finset.sum_div]

theorem priceDeep (k : Fin 3) (n i : ℕ) (hi : i<44) :
    occurrenceCost (deepAt i) k n =
      Load.unitCap k * avg (fun x => priceBoxes (deepRule k n x i hi).yes) := by
  rw [targetCost]
  exact congrArg (fun f => Load.unitCap k * avg f)
    (funext fun x => (deepRule k n x i hi).pass.total)
#print axioms priceDeep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
