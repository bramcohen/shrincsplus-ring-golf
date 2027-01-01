import SignLogRingReplies2752
import Alias29Query

/-! Compare all eight words at the three ring calls.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1900000
variable {s t : MachineState}

theorem query (l : Port s) (r : Port t)
    (same : ∀ i : ℕ, i < 8 → t.getMem (4096 + w (8*i)) = s.getMem (4096 + w (8*i))) :
    hashInput t = hashInput s := by
  let words := fun i => s.getMem (4096 + w (8*i))
  exact (hashInput_eq_mkQuery t 4096 1 le_rfl words r.input r.len (by decide) (by decide) same).trans
    (hashInput_eq_mkQuery s 4096 1 le_rfl words l.input l.len (by decide) (by decide)
      (fun _ _ => rfl)).symm

theorem seedQ (l : Port s) (r : Port t)
    (hdr : t.getMem 4096#64 = s.getMem 4096#64) (pad : t.getMem 4112#64 = s.getMem 4112#64)
    (low : t.getMem 16#64 = s.getMem 16#64) (high : t.getMem 24#64 = s.getMem 24#64)
    (base : t.getReg .x4 = s.getReg .x4) :
    hashInput (seed.res.toState t) = hashInput (seed.res.toState s) := by
  apply query (s := seed.res.toState s) (t := seed.res.toState t) ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩
  intro j hj
  interval_cases j <;> simp [w,Result.toState_getMem,seed.res,memEval,Addr.eval,E.eval,BinOp.eval,
    l.input,r.input,hdr,pad,low,high,base]

theorem pairQ (l : Port s) (r : Port t)
    (hdr : t.getMem 4096#64 = s.getMem 4096#64) (pad : t.getMem 4112#64 = s.getMem 4112#64)
    (serial : t.getReg .x28 = s.getReg .x28)
    (e13 : t.getReg .x13 = s.getReg .x13)
    (e14 : t.getReg .x14 = s.getReg .x14)
    (e15 : t.getReg .x15 = s.getReg .x15)
    (e16 : t.getReg .x16 = s.getReg .x16)
    (e17 : t.getReg .x17 = s.getReg .x17)
    (e18 : t.getReg .x18 = s.getReg .x18) :
    hashInput (pair.res.toState t) = hashInput (pair.res.toState s) := by
  apply query (s := pair.res.toState s) (t := pair.res.toState t)
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩
  intro j hj
  interval_cases j <;> simp [w,Result.toState_getMem,pair.res,memEval,Addr.eval,E.eval,BinOp.eval,
    l.input,r.input,hdr,pad,serial,e13,e14,e15,e16,e17,e18]

theorem linkQ (l : Port s) (r : Port t)
    (hdr : t.getMem 4096#64 = s.getMem 4096#64) (pad : t.getMem 4112#64 = s.getMem 4112#64)
    (serial : t.getReg .x28 = s.getReg .x28)
    (e13 : t.getReg .x13 = s.getReg .x13)
    (e14 : t.getReg .x14 = s.getReg .x14)
    (e15 : t.getReg .x15 = s.getReg .x15) :
    hashInput (link.res.toState t) = hashInput (link.res.toState s) := by
  apply query (s := link.res.toState s) (t := link.res.toState t)
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩
  intro j hj
  interval_cases j <;> simp [w,Result.toState_getMem,link.res,memEval,Addr.eval,E.eval,BinOp.eval,
    l.input,r.input,hdr,pad,serial,e13,e14,e15]

#print axioms query
#print axioms seedQ
#print axioms pairQ
#print axioms linkQ
end Alias29.U2752.Signer.Scan.RingRows.Twin
