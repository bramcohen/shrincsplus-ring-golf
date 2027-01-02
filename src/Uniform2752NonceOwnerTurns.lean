import Uniform2752NonceReachedReads
import Uniform2752NonceOwnerQuery
import SignLogRingReadBits2752

/-! See ReaderOwnerTurns2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Alias29.U2752.Signer.Scan
open Alias29.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.RingMeta (item bits slot)

variable {x : Paid} {d w z s i a b u d₀ w₀ z₀ : MachineState} {y : ℕ}

theorem Retained.heldTurns (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w y u z a b)
    (launch : Launch x d w) (copy : Attached.Route.OwnerInputs a s) :
    (s.getByte 0x1444).toNat = Forward.direction (Forward.route r.a) 0 ∧
    (s.getByte 0x144c).toNat = Forward.direction (Forward.route r.a) 1 := by
  have read (j : ℕ) (hi : j < 2) :
      (extractByte (s.getMem (slot j)) 4).toNat = Forward.direction (Forward.route r.a) j := by
    have small : (slot j).toNat < 0x18f8 := by rw [slot,BitVec.toNat_ofNat]; omega
    rw [copy _ (.inl small),f.pair.first.ready.records j (by omega),
      ringDirection,r.routeWord f launch]
  exact ⟨read 0 (by decide),read 1 (by decide)⟩

#print axioms Retained.heldTurns
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2754.Compiler
open CappedWriter (Trial)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (Search input result)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer lower)
open PathWire (profile observed lowerNode ownerNode)
open Reveal.Opening (Row half record)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l r : Receipt}

open _root_.Alias29.U2752.Signer.MenuMiss (degree)

theorem Receipt.Shared.turns (same : l.Shared r) :
    Row.half.side l.tipAt = Row.half.side r.tipAt ∧
    Row.quarter.side l.tipAt = Row.quarter.side r.tipAt := by
  have left := l.r.heldTurns l.front l.launch l.held.left
  have right := r.r.heldTurns r.front r.launch r.held.left
  rw [same.accepted] at left
  have first : l.v.getByte 0x1444 = r.v.getByte 0x1444 :=
    BitVec.eq_of_toNat_eq (left.1.trans right.1.symm)
  have second : l.v.getByte 0x144c = r.v.getByte 0x144c :=
    BitVec.eq_of_toNat_eq (left.2.trans right.2.symm)
  constructor
  · change (l.v.getByte 0x1444 == 1) = (r.v.getByte 0x1444 == 1)
    rw [first]
  · change (l.v.getByte 0x144c == 1) = (r.v.getByte 0x144c == 1)
    rw [second]

theorem Receipt.Shared.degrees (same : l.Shared r)
    {d w u z a b d' w' u' z' a' b' : MachineState} {m n : ℕ}
    (f : Front l.x d w m u z a b) (lx : Launch l.x d w)
    (g : Front r.x d' w' n u' z' a' b') (ly : Launch r.x d' w')
    (j : ℕ) (hj : j < 2) : degree a j = degree a' j ∧ degree a j ≤ 7 := by
  refine ⟨?_,f.pair.first.ready.parameters.digits j hj⟩
  rw [l.r.menuDegrees f lx j hj,r.r.menuDegrees g ly j hj,same.accepted]

#print axioms Receipt.Shared.turns
#print axioms Receipt.Shared.degrees
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
