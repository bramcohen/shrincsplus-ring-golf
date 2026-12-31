import Uniform2752NonceDeepRows
import ReaderPhysicalAvailable2752

/-! Recover snapshot operands from realization alone at its witness hash. See NonceBeforeOwner2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Count (rowNodes signerRows)
open Uniform2754.Calls.Wire (widen)
open Physical (packed)
open Installed (U sampled)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

theorem beforeOwner {x : Paid} {a : MachineState} (rows : OrdinaryRows x a) :
    ∀ i, i < 8 * 2^(height x.p).value.toNat →
      ordinaryNode a (Row2.dst .labels i) =
        rowNodes (widen (packed x.p)) (U (sampled x.sk x.h) x.h) 2 i := by
  obtain ⟨d,w,y,u,z,b,f,_,log⟩ := rows.logged
  obtain ⟨v,⟨m,t,meta,input,path,last,out⟩,kept⟩ := log
  have labels := (signerRows f meta).replayAll path input
  intro i hi
  have lim := Nat.pow_le_pow_right (n := 2) (by decide) last.hi
  have fits : i < RingRows.width (height x.p).value.toNat 2 := by
    unfold RingRows.width
    rw [show (height x.p).value.toNat + 2 + 1 = (height x.p).value.toNat + 3 by omega,pow_add]
    omega
  exact (RowRead.copiedLabel out last kept i hi).trans (labels i fits)

#print axioms beforeOwner
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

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
open _root_.Alias29.U2752.Verifier (Unary Forward)
open _root_.Alias29.U2752.Signer.Scan.RingRows (w)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (initial pairQuery parentAt closeAt)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (nodeOf menuPair menuUnary)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Position)
open Bottom (Row Site Degree)

open _root_.Alias29.U2752.Signer.Scan (RingRows Stores)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin
  (SeedPort seedPacket keyRegs readSeedValue seedRegs)
open _root_.Alias29.U2752.SignerLog (sub layout_ok size_lt_limit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid beforeOwner OrdinaryRows)
open _root_.Alias29.U2752.Verifier (Unpack)
open Installed (U seedCell sampled)
variable {x : Paid} {d w₀ z s t u a b v m : MachineState} {y k : ℕ}

def physicalZeros (sk : SecretKey) (g : Hash) (p : P) : Zeros p := fun c =>
  let pair := Installed.locator (widen (packed p)) (siteIndex p c)
  let labels := U (sampled sk g) g
  (labels pair.1,labels pair.2)

theorem physicalRowZeros (sk : SecretKey) (g : Hash) (p : P) :
    RowZeros (rowNodes (widen (packed p)) (U (sampled sk g) g)) (physicalZeros sk g p) := by
  intro c
  rw [rowNodes,dif_pos (show 2 ≤ 2 ∧ 2 ≤ 45 by decide),
    rowNodes,dif_pos (show 2 ≤ 2 ∧ 2 ≤ 45 by decide)]
  exact ⟨limbsSmall _,projectLimbs _,projectLimbs _⟩

theorem Snapshot.beforeOperands (r : Snapshot x.p) (rows : OrdinaryRows x r.before) :
    r.Operands (physicalZeros x.sk x.h x.p) := by
  apply r.ofCopies _ _ _ (physicalRowZeros x.sk x.h x.p)
  rw [numOwners]
  exact beforeOwner rows

theorem Snapshot.realOperands {p : P} (r : Snapshot p) {sk : SecretKey} {g : Hash}
    (real : r.Realized sk g) : r.Operands (physicalZeros sk g p) := by
  obtain ⟨_,_,paid,_,_,_,_,_,rfl,rfl,rfl,_,_,ordinary,d',w',z',s',t',⟨ret⟩⟩ := real
  exact r.beforeOperands ordinary

#print axioms physicalRowZeros
#print axioms Snapshot.beforeOperands
#print axioms Snapshot.realOperands

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
