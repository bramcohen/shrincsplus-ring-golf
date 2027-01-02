import SignLogOwnerDeepReplay2752

/-! See SignLogOwnerDeepReplay2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.RingRows
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
variable {s : MachineState}

theorem FixedStamp.seedRun (hp : s.pc = pc 94) (p : Port s) (h : Hash)
    (deep : DeepSerial (s.getReg .x4 + w (256*35))) :
    let t := readSeed.res.toState (answer h (seed.res.toState s))
    FixedStamp h s t 1 24 := by
  dsimp only
  refine ⟨Stamped.seedRun hp p h,?_⟩
  intro g eq a hdr
  let q := seed.res.toState s
  have port : Port q := ⟨p.mode,p.input,p.len,p.output⟩
  have header : q.getMem 4096 = s.getMem 4096 := by
    simp [q,w,Result.toState_getMem,seed.res,memEval,Addr.eval,E.eval,BinOp.eval,p.input,BitVec.sub_eq_add_neg] <;> rfl
  have tag : q.getMem 4104 = s.getReg .x4 + w (256*35) := by
    simp [q,w,Result.toState_getMem,seed.res,memEval,Addr.eval,E.eval,BinOp.eval,p.input,BitVec.sub_eq_add_neg] <;> rfl
  have next : RowHeader q a := by rw [RowHeader,header]; exact hdr
  rw [eq.answer port next (by rw [tag]; exact deep)]
  exact Stamped.seedRun hp p g

theorem FixedStamp.pairRun (hp : s.pc = pc 136) (p : Port s) (h : Hash)
    (deep : DeepSerial (s.getReg .x28)) :
    let t := readPair.res.toState (answer h (pair.res.toState s))
    FixedStamp h s t 1 34 := by
  dsimp only
  refine ⟨Stamped.pairRun hp p h,?_⟩
  intro g eq a hdr
  let q := pair.res.toState s
  have port : Port q := ⟨p.mode,p.input,p.len,p.output⟩
  have header : q.getMem 4096 = s.getMem 4096 := by
    simp [q,w,Result.toState_getMem,pair.res,memEval,Addr.eval,E.eval,BinOp.eval,p.input,BitVec.sub_eq_add_neg] <;> rfl
  have tag : q.getMem 4104 = s.getReg .x28 := by
    simp [q,w,Result.toState_getMem,pair.res,memEval,Addr.eval,E.eval,BinOp.eval,p.input,BitVec.sub_eq_add_neg] <;> rfl
  have next : RowHeader q a := by rw [RowHeader,header]; exact hdr
  rw [eq.answer port next (by rw [tag]; exact deep)]
  exact Stamped.pairRun hp p g

theorem FixedStamp.linkRun (hp : s.pc = pc 168) (p : Port s) (h : Hash)
    (deep : DeepSerial (s.getReg .x28 - 256)) :
    let t := readLink.res.toState (answer h (link.res.toState s))
    FixedStamp h s t 1 27 := by
  dsimp only
  refine ⟨Stamped.linkRun hp p h,?_⟩
  intro g eq a hdr
  let q := link.res.toState s
  have port : Port q := ⟨p.mode,p.input,p.len,p.output⟩
  have header : q.getMem 4096 = s.getMem 4096 := by
    simp [q,w,Result.toState_getMem,link.res,memEval,Addr.eval,E.eval,BinOp.eval,p.input,BitVec.sub_eq_add_neg] <;> rfl
  have tag : q.getMem 4104 = s.getReg .x28 - 256 := by
    simp [q,w,Result.toState_getMem,link.res,memEval,Addr.eval,E.eval,BinOp.eval,p.input,BitVec.sub_eq_add_neg] <;> rfl
  have next : RowHeader q a := by rw [RowHeader,header]; exact hdr
  rw [eq.answer port next (by rw [tag]; exact deep)]
  exact Stamped.linkRun hp p g

#print axioms FixedStamp.seedRun
#print axioms FixedStamp.pairRun
#print axioms FixedStamp.linkRun
end Alias29.U2752.Signer.Scan.RingRows
end
