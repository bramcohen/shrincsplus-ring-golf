import SignLogRetainedTopFields2752

/-! See SignLogRetainedTopFields2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start walkCapacity mono)
open HT3.Frames (capacity)
open TopBatch (read Valid w)
variable {r s t u v : MachineState} {hash : Hash} {j k n m a d p : Nat} {b : Word}
  {im : Image} {g : HT3.Loop.Layout} {xs : TopBatch.Items} {cost : ExecCost}
open Uniform2752.JoinLabel
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
variable {x : Word}

open HT3.Frames (addr leafNo)
open HT3.Launch.Layout (roundtrip modulus_ok)
variable {seed : BitVec 128} {ra sp : Word}

theorem RequestFields.headerAt (fields : RequestFields v j) (ptr : v.getReg .x4 = frame j) :
    TopHash.header v = HT3.Frames.header j (HT3.Frames.origin j) (HT3.Frames.level j) := by
  rw [TopHash.header,ptr]
  exact fields.header

theorem RequestFields.pointer (fields : RequestFields v j) (ptr : v.getReg .x4 = frame j)
    (tip : 412 ≤ j) :
    TopHash.triple v = HT3.Frames.w (0x80000 + 72 * leafNo j) := by
  rw [TopHash.triple,ptr]
  exact fields.triple tip

theorem RequestFields.parentAt (fields : RequestFields v j) (ptr : v.getReg .x4 = frame j) :
    TopHash.parent v = addr (j/2) := by
  rw [TopHash.parent,ptr]
  exact fields.parent

theorem StaticCopy.modulusAt (copy : StaticCopy r v)
    (a : HT3.Launch.Loaded .sign hash seed ra sp r)
    (lo : 2 ≤ j) (hi : j < 824) (ptr : v.getReg .x4 = frame j)
    (fit : Fits m) (eq : TopHash.modulus v = divisor m) :
    m = HT3.Frames.modulus (j/2) := by
  have here := copy.requestFields a (by omega) hi
  have up := copy.requestFields a (j := j/2) (by omega) (by omega)
  obtain ⟨ok,round⟩ := modulus_ok (j := j/2) (by omega)
  have modEq : divisor m = divisor (HT3.Frames.modulus (j/2)) := by
    rw [← eq,TopHash.modulus,here.parentAt ptr]
    exact up.modulus.trans round
  have keys := congrArg BitVec.toNat modEq
  unfold divisor at keys
  rw [bv_ofNat_toNat_of_lt (fit.2.1.trans_lt (by decide)),
    bv_ofNat_toNat_of_lt (ok.2.1.trans_lt (by decide))] at keys
  exact keys

#print axioms RequestFields.headerAt
#print axioms RequestFields.pointer
#print axioms RequestFields.parentAt
#print axioms StaticCopy.modulusAt
end Alias29.U2752.SignerLog.HT3Walk
end
