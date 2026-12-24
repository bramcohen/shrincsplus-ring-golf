import Uniform2754DrawPKernel
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows RateAudit Finset Census Batch Distinct Load
open _root_.Alias29.U2754.DigestP ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]
variable (P : Point)
variable {d : Grid B} (a : TableLaw d)
variable (w : Row) (ν : Law K) (m : K → Mask (Fin 512)) (μ : Law I) (x : Place → I → ℚ)

-- Keep the new key distribution and sequence length on both sides.
def replay (t : K → Carry P) := ∀ g : (Place → ℚ) → ℚ,
  μ.ev (fun i => g (fun j => x j i)) = ν.ev fun k =>
    batch (Draw2754P.conditionalDraw P (m k) (t k)) (fun u H => g (fun j => a.readAt m k u j (H j)))
      (2^40+w.cap) (fun _ => 0) default

theorem replay_iff (t : K → Carry P) (old : K → _root_.Alias29.Digest.Carry) :
    replay P a w ν m μ x t ↔ a.Replay w ν m μ x old := by
  have h (k : K) := same_draw P (m k) (t k) (old k)
  simp only [replay,TableLaw.Replay,h]

#print axioms replay_iff
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
