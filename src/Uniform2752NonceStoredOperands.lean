import Uniform2752NonceQuarterLoads

/-! Recover both quarter operands from the stored signer descent. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.U2752.Verifier.Unary (Node)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead
  (AllRows params depth_eq copiedLabel)

theorem numOwners (p : P) : owners p = 2^(height p).value.toNat := by
  unfold owners height
  split_ifs <;> first | rfl | omega

variable {x : Paid} {d w z s i d' w' u z' b : MachineState} {y : ℕ}

theorem Snapshot.ofStored (r : Snapshot x.p) (ret : Retained x d w z s i)
    (f : Front x d' w' y u z' r.before b) (launch : Launch x d' w')
    (log : StoredLog x.h x.p z' r.before) (N : ℕ → ℕ → Node) (zeros : Zeros x.p)
    (eqs : ∀ a, _root_.Alias29.U2752.Signer.Scan.Stores.RingMeta.Ordinary z' a → AllRows x.h ret.a a N)
    (data : RowZeros N zeros) : r.Operands zeros := by
  apply r.ofCopies N zeros _ data
  obtain ⟨v,⟨a,t,meta,input,path,last,out⟩,kept⟩ := log
  have eq := depth_eq ret
  rw [← eq] at path input last out
  have labels := (eqs a meta).replayAll path (params ret f launch meta) input
  intro m hi
  rw [numOwners,← eq] at hi
  have lim := Nat.pow_le_pow_right (n := 2) (by decide) last.hi
  have fits : m < _root_.Alias29.U2752.Signer.Scan.RingRows.width (_root_.Alias29.U2752.Verifier.Forward.depth ret.a) 2 := by
    unfold _root_.Alias29.U2752.Signer.Scan.RingRows.width
    rw [show _root_.Alias29.U2752.Verifier.Forward.depth ret.a + 2 + 1 = _root_.Alias29.U2752.Verifier.Forward.depth ret.a + 3 by omega,pow_add]
    omega
  exact (copiedLabel out last kept m hi).trans (labels m fits)

#print axioms numOwners
#print axioms Snapshot.ofStored

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
