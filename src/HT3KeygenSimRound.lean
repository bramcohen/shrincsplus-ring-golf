import HT3KeygenRound

/-! A keygen round at a live mark. Both paths through the selector
lead to the ideal query for that mark. The round price and frame hold
for each possible answer. -/

namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree LeafMark Signer.HT3Marks
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open HT3Triple (Active price)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Wire (mkQuery_blocks)

variable {s t : MachineState} {f d k : Nat} {es : List Node} {x : Node}

/-- The absorbing path has an extra selector and paired loads. -/
def extraCycles (d k : Nat) :=
  if a : 13 ≤ d ∧ d < 22 then Fold.cycles ⟨d-13,by omega⟩ k else 0

def ordinary (d k : Nat) := 24 + extraCycles d k

private theorem select (a : Active s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) :
    ∃ u, Steps Mode.keygen.image s (3 + Retained.extra d k) (3 + extraCycles d k) u ∧
      u.pc = Mode.keygen.header ∧ RegsPreserved Fold.changed s u ∧ Context u f d es ∧
      Packet u x (pair d k es) ∧ ∀ p, Outside .keygen p → u.getMem p = s.getMem p := by
  have r := a.ready
  obtain ⟨b,sb,pc,_,rb,mb⟩ := mark r.pc hf hd hk.le r.step r.stop r.ptr
  rw [if_neg hk.ne] at pc
  obtain ⟨u,bu,pu,ru,mu⟩ := select_run pc ((rb _ (by decide)).trans r.digit) hd
  have regs : RegsPreserved [.x20] s u := rb.trans ru (by decide) (by decide)
  have mem (p : Word) := (mu p).trans (mb p)
  have ctx := a.ctx.keep hd (regs _ (by decide)) (fun p _ => mem p)
  have node : NodeRegs u .x13 .x14 .x15 x :=
    ⟨(regs _ (by decide)).trans a.node.1,(regs _ (by decide)).trans a.node.2.1,
      (regs _ (by decide)).trans a.node.2.2⟩
  by_cases small : d < 13
  · rw [if_pos small] at pu
    simp only [Retained.extra,extraCycles,dif_neg (show ¬ (13 ≤ d ∧ d < 22) by omega)]
    exact ⟨u,sb.trans bu,pu,regs.mono (by decide),ctx,
      Packet.plain small node (ctx.pad small),fun p _ => mem p⟩
  · rw [if_neg small] at pu
    let i : Fin 9 := ⟨d-13,by omega⟩
    have ix : 13+i.val = d := by change 13+(d-13) = d; omega
    have limit : k < 42 := by unfold LeafMark.last at hk; split at hk <;> omega
    obtain ⟨v,uv,pv,load⟩ := Fold.select_pair i limit pu
      (by rw [ix,regs _ (by decide),r.digit]) ((regs _ (by decide)).trans r.step)
      ((regs _ (by decide)).trans r.ports.input) ((regs _ (by decide)).trans r.ends)
    simp only [Retained.extra,extraCycles,dif_pos (show 13 ≤ d ∧ d < 22 by omega)]
    refine ⟨v,(sb.trans bu).trans uv,pv,regs.trans load.regs (by decide) (by decide),
      ctx.keep hd (load.regs _ (by decide)) ?_,?_,?_⟩
    · intro p hp
      exact load.frame _ (by unfold Protected at hp; omega)
    · rw [← ix]
      exact Packet.absorb i limit load node (ix.symm ▸ ctx.ends)
    · intro p hp
      have := hp.1
      exact (load.frame p (by omega)).trans (mem p)

/-- One call, including the mark test, packet writer and answer reduction. -/
theorem round (a : Active s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) :
    SimRun Mode.keygen.image s (hQuery (Top.stepQuery f d k es x)) (price d k)
      (fun t y c => Active t f d (k+1) es (chainNodeOf y) ∧
        RegsPreserved Fold.modified s t ∧
        (∀ p, Outside .keygen p → t.getMem p = s.getMem p) ∧
        c = ⟨price d k,ordinary d k + ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  have r := a.ready
  obtain ⟨u,su,pc,ru,ctx,pkt,mu⟩ := select a hf hd hk
  have ports : Ports u := ⟨(ru _ (by decide)).trans r.ports.mode,
    (ru _ (by decide)).trans r.ports.input,(ru _ (by decide)).trans r.ports.len,
    (ru _ (by decide)).trans r.ports.output,(ru _ (by decide)).trans r.ports.radix⟩
  obtain ⟨v,uv,pv,op,p,valid,query,rv,mv⟩ := header_tree pc ports
  have st := (ru _ (by decide)).trans r.step
  have bound : k < 128 := by unfold LeafMark.last at hk; split at hk <;> omega
  have eq := query.trans (pkt.query ctx.baseReg st ctx.tree bound)
  have blocks : (Top.stepQuery f d k es x).blocks = 1 := by rw [← eq,query,mkQuery_blocks]
  have run := SimRun.steps_then (su.trans uv) (SimRun.of_hash op p.mode valid eq)
  rw [show price d k = 3 + Retained.extra d k + 7 + 1 + 11 by unfold price; omega]
  refine SimRun.then_steps_var run ?_
  rintro _ y _ ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  obtain ⟨t,vt,pt,step,value,rt,mt⟩ := answer_run pv p y
  have keep : RegsPreserved Fold.modified s t :=
    (ru.trans rv (by decide) (by decide) (c := Fold.changed)).trans rt (by decide) (by decide)
  refine ⟨11,14,t,le_rfl,vt,⟨⟨pt,⟨(keep _ (by decide)).trans r.ports.mode,
    (keep _ (by decide)).trans r.ports.input,(keep _ (by decide)).trans r.ports.len,
    (keep _ (by decide)).trans r.ports.output,(keep _ (by decide)).trans r.ports.radix⟩,
    (keep _ (by decide)).trans r.ends,?_,?_,(keep _ (by decide)).trans r.stop,?_⟩,
    ctx.keep hd ((rt _ (by decide)).trans (rv _ (by decide))) ?_,
    FoldRound.Represents.parts value⟩,keep,?_,?_⟩
  · rw [rt _ (by decide),rv _ (by decide),ru _ (by decide),r.digit]
  · rw [step,rv _ (by decide),st,BitVec.ofNat_add]
    rfl
  · intro eq
    contradiction
  · intro w hw
    unfold Protected at hw
    exact (mt _ (by omega)).trans (mv _ (by omega))
  · intro w hw
    have := hw.1
    exact (mt _ (by omega)).trans ((mv _ (by omega)).trans (mu w hw))
  · simp only [blocks,Nat.mul_one,ExecCost.add,ExecCost.mk.injEq,ordinary]
    exact ⟨trivial,by omega,trivial,trivial⟩

#print axioms round
end Alias29.U2752.Keygen.LeafSim
