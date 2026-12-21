import Uniform2754ChainLateProofDpTerminalInj
import Uniform2754ChainLateProofFactor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp

def boxMass (X : Ticket → Prop) (Y : Fin n → Ticket → Prop) :=
  probability X * ∏ i, probability (Y i)

theorem terminal_box (U : Finset (Sample n j)) (inj : Set.InjOn (tickets (n:=n) (j:=j)) (↑U))
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (hit : ∀ d ∈ U, X d.1 ∧ ∀ i, Y i (d.2.1 i)) :
    (∑ d ∈ U, atomMass d) ≤ boxMass X Y := by
  let g := fun w : Ticket × Bucket n =>
    Masks.ind (X w.1) * (∏ i, Masks.ind (Y i (w.2 i))) / Fintype.card (Bucket n) / Fintype.card Ticket
  calc
    _ = ∑ w ∈ U.image tickets, g w := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro d hd
      obtain ⟨hx,hy⟩ := hit d hd
      simp [atomMass,g,tickets,Masks.ind,hx,hy]
    _ ≤ ∑ w, g w := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro w _ _
      have nn (P : Prop) : 0 ≤ Masks.ind P := by unfold Masks.ind; split <;> norm_num
      exact div_nonneg (div_nonneg (mul_nonneg (nn _) (prod_nonneg fun i _ => nn _))
        (by positivity)) (by positivity)
    _ = _ := by
      unfold g boxMass probability
      rw [Fintype.sum_prod_type,←productMean (fun i y => Masks.ind (Y i y))]
      unfold avg
      simp only [←Finset.sum_div,←mul_sum,←sum_mul]
      ring

#print axioms terminal_box
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
