import SignLogRingReadSearch2752
import SignLogRetainedWords2752
import VerifierRingWalk2752
import SignLogA5QuarterInputs2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

noncomputable def ordinaryNode (a : MachineState) (p : BitVec 64) : Verifier.Unary.Node :=
  let v := Signer.MenuChain.load a p
  ⟨v.lo,v.mid,v.hi⟩

/-- Carry at the first physical seek. The selected offer determines the
wire later, so the two shallow marks and the quarter nonce are shared
parameters of the two sides. -/
structure OrdinaryRows (x : Paid) (a : MachineState) : Prop where
  logged : ∃ d w y u z b, Front x d w y u z a b ∧ Launch x d w ∧ StoredLog x.h x.p z a
  result : ∀ {d w z s i b u d₀ w₀ z₀ : MachineState} {y : ℕ} (r : Retained x d w z s i),
    Front x d₀ w₀ y u z₀ a b → KeptCopy a s →
    let D := RingWalk.fields r.a r.wire
    let j := Forward.direction (Forward.route r.a) 1
    let l := Forward.direction (Forward.route r.a) 0
    let P := Signer.MenuMiss.row x.rowIndex l j
    RingWalk.labels r.a r.wire x.h = RingWalk.descend x.h r.a D 1
      (RingWalk.parent x.h r.a D 1 (ordinaryNode a P,ordinaryNode a (P+32))) ∧
      (∀ j, j < 2 → Signer.MenuMiss.degree a j = Forward.value r.a j) ∧
      x.rowIndex = Forward.seed r.a ∧
      D.header.toNat = 256 * Packets.pos x.p + 231 ∧
      (s.getByte 0x1444).toNat = l ∧ (s.getByte 0x144c).toNat = j

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
