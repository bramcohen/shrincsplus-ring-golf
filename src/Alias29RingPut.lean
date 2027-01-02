import Alias29RingPacket
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false

theorem pair (s : MachineState) {hdr : Word} {x y : Node} (p : Port s hdr)
    (a : NodeRegs s .x13 .x14 .x15 x) (b : NodeRegs s .x16 .x17 .x18 y)
    (hp : s.pc = pc 136) :
    ∃ t, Steps Sign.image s 21 21 t ∧ t.pc = pc 157 ∧ Loaded s t hdr (s.getReg .x28) x y := by
  have v := run 136 21 putPair (by decide) s hp (by
    simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, putPair.res, and_true, true_and]
    rw [p.src];decide)
  let t := putPair.res.toState s
  have buf : ∀ j < 8, t.getMem (4096#64 + BitVec.ofNat 64 (8*j)) = packet hdr (s.getReg .x28) x y j := by
    intro j hj
    obtain ⟨l,m,n⟩ := a
    obtain ⟨d,e,f⟩ := b
    interval_cases j <;> simp [t,Result.toState_getMem,putPair.res,memEval,Addr.eval,E.eval,BinOp.eval,
      p.src,p.a,p.b,l,m,n,d,e,f,packet,hi]
  have q : Port t hdr := ⟨p.op,p.src,p.len,p.dst,buf 0 (by decide),buf 2 (by decide)⟩
  refine ⟨_,v,rfl,q,inputReady t q buf,?_,SymState.regsPreserved rfl s _⟩
  apply Pk.SymState.memEqOutside
  intro kv h z hz
  have h0 := hz (0x1000,0x1060) (by simp [Pk.hashBufRange])
  simp only [putPair.res,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    (intro he;have := congrArg BitVec.toNat he; simp [Addr.eval,E.eval,p.src] at this;omega)
theorem monoPut (seed : Bool) (s : MachineState) {hdr : Word} {x : Node} (p : Port s hdr)
    (a : NodeRegs s .x13 .x14 .x15 x)
    (hp : s.pc = pc (if seed then 100 else 169)) :
    ∃ t, Steps Sign.image s 13 13 t ∧ t.pc = pc (if seed then 113 else 182) ∧ Loaded s t hdr (s.getReg .x28) x 0 := by
  let t := putOne.res.st.toState s (pc (if seed then 113 else 182))
  have v : Steps Sign.image s 13 13 t := by
    cases seed
    · exact run 169 13 putOne (by decide) s hp (by simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, putOne.res, and_true, true_and];rw [p.src];decide)
    · exact run 100 13 putSeed (by decide) s hp (by simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, putSeed.res, and_true, true_and];rw [p.src];decide)
  have buf : ∀ j < 8, t.getMem (4096#64 + BitVec.ofNat 64 (8*j)) = packet hdr (s.getReg .x28) x 0 j := by
    intro j hj
    obtain ⟨l,m,n⟩ := a
    interval_cases j <;> simp [t,SymState.toState_getMem,putOne.res,memEval,Addr.eval,E.eval,BinOp.eval,
      p.src,p.a,p.b,l,m,n,packet,hi,nodeLo0,nodeLo1,nodeHiBit]
  have q : Port t hdr := ⟨p.op,p.src,p.len,p.dst,buf 0 (by decide),buf 2 (by decide)⟩
  refine ⟨_,v,rfl,q,inputReady t q buf,?_,SymState.regsPreserved rfl s _⟩
  apply Pk.SymState.memEqOutside
  intro kv h z hz
  have h0 := hz (0x1000,0x1060) (by simp [Pk.hashBufRange])
  simp only [putOne.res,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    (intro he;have := congrArg BitVec.toNat he; simp [Addr.eval,E.eval,p.src] at this;omega)
#print axioms monoPut
#print axioms pair
end Alias29.Images.Ring
