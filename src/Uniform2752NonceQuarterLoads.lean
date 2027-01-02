import ReaderPhysicalLive2752
import Uniform2752NonceAllRows

/-! Identify quarter loads with the ordered copied row labels. See NonceCount2752.md. -/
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
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ordinaryNode)
open _root_.Alias29.U2752.Verifier.Unary (Node)

def asTriple (x : Node) : Triple := ⟨x.lo,x.mid,x.high⟩

theorem quarterAddresses (o t : ℕ) :
    let a := _root_.Alias29.U2752.Signer.MenuMiss.row o ((t-2)/2) ((t-2)%2)
    let c := 4*o+(t-2)
    a = _root_.Alias29.U2752.Signer.Scan.Row2.dst .labels (2*c) ∧ a+32 = _root_.Alias29.U2752.Signer.Scan.Row2.dst .labels (2*c+1) := by
  dsimp only [_root_.Alias29.U2752.Signer.MenuMiss.row,_root_.Alias29.U2752.Signer.MenuMiss.w,_root_.Alias29.U2752.Signer.Scan.Row2.dst,_root_.Alias29.U2752.Signer.Scan.Row2.word]
  constructor
  · congr 1 <;> omega
  · rw [show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl,← BitVec.ofNat_add]
    congr 1 <;> omega

variable {p : P} (r : Snapshot p) (N : ℕ → ℕ → Node) (zeros : Zeros p)

def RowZeros : Prop :=
  ∀ c : Sites p, (N 2 (2*c.val+1)).high.toNat < 2 ∧
    projectTriple (asTriple (N 2 (2*c.val))) = (zeros c).1 ∧
    projectTriple (asTriple (N 2 (2*c.val+1))) = (zeros c).2

theorem Snapshot.ofCopies
    (copy : ∀ m, m < 8*owners p → ordinaryNode r.before (_root_.Alias29.U2752.Signer.Scan.Row2.dst .labels m) = N 2 m)
    (data : RowZeros N zeros) : r.Operands zeros := by
  intro o t h i
  let c := (cell o h i).1
  have bound : c.val < 4*owners p := c.isLt
  have l := congrArg asTriple (copy (2*c.val) (by omega))
  have u := congrArg asTriple (copy (2*c.val+1) (by omega))
  let a := _root_.Alias29.U2752.Signer.MenuMiss.row o.val ((t.val-2)/2) ((t.val-2)%2)
  have L : a = _root_.Alias29.U2752.Signer.Scan.Row2.dst .labels (2*c.val) := (quarterAddresses o.val t.val).1
  have R : a+32 = _root_.Alias29.U2752.Signer.Scan.Row2.dst .labels (2*c.val+1) := (quarterAddresses o.val t.val).2
  change _root_.Alias29.U2752.Signer.MenuChain.load r.before (_root_.Alias29.U2752.Signer.Scan.Row2.dst .labels (2*c.val)) = _ at l
  change _root_.Alias29.U2752.Signer.MenuChain.load r.before (_root_.Alias29.U2752.Signer.Scan.Row2.dst .labels (2*c.val+1)) = _ at u
  change (_root_.Alias29.U2752.Signer.MenuChain.load r.before (a+32)).hi.toNat < 2 ∧
    projectTriple (_root_.Alias29.U2752.Signer.MenuChain.load r.before a) = (zeros c).1 ∧
    projectTriple (_root_.Alias29.U2752.Signer.MenuChain.load r.before (a+32)) = (zeros c).2
  rw [R,L,l,u]
  exact data c

#print axioms quarterAddresses
#print axioms Snapshot.ofCopies

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
