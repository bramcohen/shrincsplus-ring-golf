import Uniform2754HighSourceFront
import Uniform2754ChainOrderedProofSideCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

def conditionalPrice (P : Box n) (s : Boxes n) : ℚ :=
  ∑ H ∈ s, ∏ i, retained (P i) (H i)

theorem conditional_eq {s : Boxes n} {Q : Bucket n → Prop}
    (P : Box n) (h : exactFamily s Q) :
    conditionalPrice P s = probability (fun b => Q b ∧ Reentry.Uniform2754.HighSource.history P b) / probability (Reentry.Uniform2754.HighSource.history P) := by
  rw [conditionalPrice,h.join,sum_div]
  apply sum_congr rfl
  intro H _
  rw [retained_product]
  have he : Reentry.Uniform2754.HighSource.history (meetBox P H) = fun b => Reentry.Uniform2754.HighSource.history H b ∧ Reentry.Uniform2754.HighSource.history P b :=
    funext fun b => propext ((meetHistory P H b).trans and_comm)
  rw [he]
  rfl

theorem conditional_nn (P : Box n) (s : Boxes n) : 0 ≤ conditionalPrice P s := by
  unfold conditionalPrice retained
  exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity

#print axioms conditional_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
