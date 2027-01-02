import ReaderOwnerMenuPair2752
import Uniform2752NonceDirectGate
import Uniform2752NonceDependencies
import SignLogA5MatchWalk2752
import SignLogA5MenuRoot2752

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

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
open RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (OfferAt)
open Installed.DirectGate (ownerDirect)
variable {p : P} {s : MachineState}

theorem publicOffer (a : OfferAt p s) : publicAt p (_root_.Alias29.U2752.Signer.Scan.Stores.OwnerOffer.query s) :=
  ⟨ownerDirect rfl (.inl a.packetRow.1),a.packetRow.2⟩

theorem publicRoot (a : OfferAt p s) (g : _root_.Alias29.U2752.Signer.Scan.Stores.Cached.Args) (l r : BitVec 64) :
    publicAt p (_root_.Alias29.U2752.Signer.Scan.Stores.Cached.query s g l r) := by
  obtain ⟨tag,eq⟩ := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides.packetRow a g l r
  exact ⟨ownerDirect rfl (.inr (.inl tag)),eq⟩

theorem rootAnswers {q z : ShrincsGolf.Hash} (agree : ∀ Q, publicAt p Q → z Q = q Q) :
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides.RootAnswers q z p := by
  intro s a g l r
  exact agree _ (publicRoot a g l r)

#print axioms rootAnswers

theorem publicJoin (tag : (_root_.Alias29.U2752.TopHash.header s).toNat % 4096 = 1536)
    (tree : (s.getMem 0x2008).toNat = _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p) : publicAt p (_root_.Alias29.U2752.OwnerMatched.request s) := by
  obtain ⟨low,eq⟩ := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.joinPacketRow tag tree
  exact ⟨ownerDirect rfl (.inr (.inr low)),eq⟩

#print axioms publicOffer
#print axioms publicRoot
#print axioms publicJoin
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
