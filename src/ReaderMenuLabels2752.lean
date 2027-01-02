import ReaderMenuOrder2752
import SignLogRingRead2752

/-! See ReaderMenuLabels2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Reveal.Opening (Row)
open Stores.Owner (Height)
open Signer.MenuChain (load)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {x : Paid} {d w z s i a b d₀ w₀ u z₀ : MachineState}
  {h : Height} {L : Finset (Slot h)} {y : ℕ}

theorem History.labels (hist : History x.h x.p a L s)
    (rows : OrdinaryRows x a) (front : Front x d₀ w₀ y u z₀ a b)
    (r : Retained x d w z s i) (cells : HalfCells L x.rowIndex (halvesAt x s)) :
    Alias29.U2752.Verifier.RingWalk.labels r.a r.wire x.h =
      (tipNode s (halvesAt x s false),tipNode s (halvesAt x s true)) := by
  obtain ⟨start,degrees,seedEq,head,first,second⟩ := rows.read r front hist.copy
  let D := Alias29.U2752.Verifier.RingWalk.fields r.a r.wire
  have tag : Chain.Header x.p D.header := head
  have m := hist.levels tag cells
  rw [seedEq] at m start
  have sel := sideAt s .half r.a 0 first
  have sub := sideAt s .quarter r.a 1 second
  have lo := halfMark r
  have hi := quarterMark r
  have key := quarterNonce r
  rw [sel] at lo
  rw [sel,sub] at hi key
  have nonce : D.nonce = BitVec.ofNat 64
      (s.getWord32 (quartersAt r.a s (halvesAt x s) (pickSide r.a 1)+48)).toNat <<< (32 : ℕ) := by
    change BitVec.ofNat 64 r.wire.ringNonce.val <<< (32 : ℕ) = _
    rw [key] <;> rfl
  have low := m.halfOrder (A := r.a) (D := D) (degrees 0 (by decide)) lo
  have high := m.quarterOrder (A := r.a) (D := D) (degrees 1 (by decide)) hi nonce
  refine start.trans ?_
  change Alias29.U2752.Verifier.RingWalk.descend x.h r.a D 1
    (Alias29.U2752.Verifier.RingWalk.parent x.h r.a D 1 (tipNode a (rowStart r.a),tipNode a (rowStart r.a+32))) = _
  rw [Alias29.U2752.Verifier.RingWalk.descend,high,Alias29.U2752.Verifier.RingWalk.descend]
  exact low

#print axioms History.labels
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
end
