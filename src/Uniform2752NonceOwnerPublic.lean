import Uniform2752NonceDirectGate

/-! Direct owner calls. See NonceOwnerPublic2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.DirectGate
open ShrincsGolf
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0 classify_of)
open _root_.Alias29.U2752.PacketClassifier (classifyWords)
open Uniform2752.Reader.PlaceLayers (cls)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem ownerDirect {q : Query} (one : q.1 = 0)
    (tag : w0 q % 256 = 4 ∨ w0 q % 4096 = 1280 ∨ w0 q % 4096 = 1536) :
    Direct q := by
  rcases tag with off|tag
  · exact offer one off
  have low : w0 q % 256 = 0 := by omega
  refine ⟨one,.inr ?_,?_⟩
  · unfold w0 at low
    rw [Physical.word_zero] at low
    omega
  unfold cls
  rw [classify_of one (by omega)]
  unfold classifyWords
  dsimp only
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos low,
      if_neg (by omega),if_neg (by omega)]
  rcases tag with h|h
  · rw [if_pos (by omega)]
    rfl
  · rw [if_neg (by omega),if_pos (by omega)]
    rfl

#print axioms ownerDirect
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.DirectGate
