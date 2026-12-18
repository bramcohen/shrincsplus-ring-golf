import Uniform2754OrdinaryHistoryProbeOwnerLow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

variable [Fintype N] [DecidableEq N]
theorem centersPaid (C : N → Center.Row p w) :
    ((Center.pool C).card:ℚ) ≤ ∏ i,(C i).M := by
  rw [Center.pool,Fintype.card_piFinset,Nat.cast_prod]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => sparseCount (C i).cap

theorem samplesSum :
    (∑ _ : SampleIndex,Pool.scale 0) = 1 := by
  have wd : (Tree.words 4).card = 16 := by decide +kernel
  rw [sum_const,card_univ,nsmul_eq_mul]
  have h (A B D : Type) [Fintype A] [Fintype B] [Fintype D] :
      Fintype.card (A × A × B × D × D)=
      Fintype.card A*(Fintype.card A*(Fintype.card B*(Fintype.card D*Fintype.card D))) := by
    simp only [Fintype.card_prod]
  rw [h (↥(Tree.words 4)) PhysicalRanks.Column (Fin 2025),Fintype.card_coe,
    wd,Fintype.card_fin,PhysicalRanks.cardColumn]
  norm_num [Pool.scale]

theorem independentMass (v : Vector11 → ℚ) (tot : ∑ j,v j=1) :
    (∑ y : N → Rim.Draw Vector11,Rim.drawMass v y) = 1 := by
  have m : (∑ x : Rim.Draw Vector11,v x.2/1020)=1 := by
    rw [Fintype.sum_prod_type]
    simp only [←sum_div,tot,sum_const,card_univ,PhysicalRanks.cardColumn,nsmul_eq_mul]
    norm_num
  have h := Fintype.prod_sum (fun (_ : N) (x : Rim.Draw Vector11) => v x.2/1020)
  unfold Rim.drawMass
  simpa only [m,prod_const_one] using h.symm

theorem sampleMass (v : Vector11 → ℚ) (tot : ∑ j,v j=1) :
    (∑ z : SampleIndex × (N → Rim.Draw Vector11),Pool.scale 0 * Rim.drawMass v z.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [←mul_sum, independentMass v tot,mul_one,samplesSum]

#print axioms sampleMass
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
