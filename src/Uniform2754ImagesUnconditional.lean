import Uniform2754ImagesDirectPath
import Uniform2754ImagesSaved
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans)
open Alias29.U2754.Images.Format (Sig)
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5800
set_option exponentiation.threshold 600
variable (h : Packet → Ans)
theorem walkFits (r : Ring) (d : Fin 8) : (walk h r d).val < 2^120*2*131 := by
  rw [walk]
  split <;> exact fitsLabel _
variable (w : Width) (p : Position) (o : Fin 64) (x : Base × Base)
  (k : Fin (rootCount w)) (b c : Bool) (d e : Fin 8)
theorem recordFits : fits (record h w p o x k b c d e) := ⟨walkFits _ _ _,walkFits _ _ _⟩

theorem allTables (q : Sig) :
    verifyTwo h p o b c (pick c (pick b x)) d e
      (Alias29.U2754.Images.Format.emit (install q (record h w p o x k b c d e)
        (recordFits h w p o x k b c d e))) = some (actualRoot h w p o x k) := by
  rw [deliver,verifyAny]
#print axioms allTables
end
end Uniform2754.Calls.Wire.Opening
