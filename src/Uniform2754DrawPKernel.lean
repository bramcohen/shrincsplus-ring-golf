import Uniform2754DrawPScale
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows RateAudit Finset Census Batch Distinct
open _root_.Alias29.U2754.DigestP ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
theorem same_draw (P : Point) (m : Mask (Fin 512)) (t : Carry P)
    (old : _root_.Alias29.Digest.Carry) :
    conditionalDraw P m t = Load.conditionalDraw m old := by
  funext f
  rw [draw_eq, External.draw_eq]
theorem scaled_draw (P : Point) (m : Mask (Fin 512)) (t : Carry P)
    (old : _root_.Alias29.Digest.Carry)
    (f : Place → Ticket → ℚ) :
    umean Answer (oneDraw P m t f) =
      ratio P * umean Answer (_root_.Alias29.Digest.oneDraw m old f) := by
  rw [exactDraw,_root_.Alias29.Digest.exactDraw,odds_scale P,mul_assoc]

theorem same_batch (P : Point) (m : Mask (Fin 512)) (t : Carry P)
    (old : _root_.Alias29.Digest.Carry)
    (g : (c : Place → ℕ) → Body c → ℚ) (n : ℕ) (c : Place → ℕ) (H : Body c) :
    batch (conditionalDraw P m t) g n c H = batch (Load.conditionalDraw m old) g n c H := by
  rw [same_draw P m t old]

#print axioms same_draw
#print axioms scaled_draw
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
