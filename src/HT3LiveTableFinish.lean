import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

At a live heap whose untouched words agree with an installation state, the finish word of an empty frame is its list destination. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000

variable {u y : MachineState} {d : Word} {w : List Word} {j p : Nat}

theorem table_finish (ok : emptyAt w j d p) (fields : Frames.Fields j y)
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q) :
    TopSeek.word u (Frames.addr j) 4 = d := by
  obtain ⟨lo,hi,start,child,md,list,modulus,fit,space⟩ := ok
  have node := frame_bounds (j := j) (by omega) hi
  exact (live_word mem j 4 node.1.align start).trans
    ((congrArg (BitVec.zeroExtend 64) fields.finish).trans list)

#print axioms table_finish
end Alias29.U2752.HT3.Launch.Group
