import Alias29RingWrite
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open FieldTree.Sr (Amt)
def modified := Reg.x20 :: Reg.x22 :: siteClob
structure SiteEnd (p : Info) (s : MachineState) (a i w : Nat) (b : Begin)
    (t : MachineState) (y : ResultNode) (k n : Nat) : Prop where
  regs : RegsPreserved modified s t
  pc : t.pc = if i+1 < w then Ring.pc 91 else Ring.pc 209
  dst : t.getReg .x20 = BitVec.ofNat 64 (a+32)
  idx : t.getReg .x22 = BitVec.ofNat 64 (i+1)
  updates : ∃ u, Changes s u p.slot y.sibling y.guard ∧ Port u p.hdr ∧ Written u t a True y.final
  calls : n = b.degree+1

variable {s t : MachineState} {p : Info} {a i w : Nat} {b : Begin}
theorem siteRun (h : Prime p s i) (d : Supply p s i b) (out : WriteTo s a i w) :
    Amt Sign.image s (Body p b) (37*b.degree+70) (SiteEnd p s a i w b) := by
  obtain ⟨u,j,e,jb,f,r,m⟩ := startBody h d
  rw [show 37*b.degree+70 = 20+(37*b.degree+44+6) by omega]
  refine Amt.steps e jb jb ?_
  have z := bodyRun f
  refine SimRun.then_steps_var (M:=6) z ?_
  rintro v y c ⟨k,hk,cs,cy,cc,g⟩ _
  have keep : RegsPreserved siteClob s v := by
    intro q hq
    by_cases h3 : q = .x3
    · subst q;exact g.rad.trans h.r.symm
    · exact (g.reg q (by simp only [siteClob,loadClob,free,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢;tauto)).trans (r q hq)
  have dt : WriteTo v a i w := ⟨out.data,out.bound,out.lt,
    (keep _ (by decide)).trans out.dst,(keep _ (by decide)).trans out.width,(keep _ (by decide)).trans out.pos⟩
  obtain ⟨t,jt,wc⟩ := saveFinal g.pos dt g.node
  refine ⟨_,_,_,le_rfl,jt,k+6,by omega,?_,?_,?_,?_,wc.pcNext,wc.addr,wc.inc,⟨v,?_,g.port,wc.word⟩,?_⟩
  · simp only [ExecCost.add];omega
  · simp only [ExecCost.add,Nat.add_zero];omega
  · simp only [ExecCost.add,Nat.add_zero];exact cc
  · intro q hq
    simp only [modified,List.mem_cons] at hq
    exact (wc.regs q (by simp;tauto)).trans (keep q (by tauto))
  · have h0 : Changes s u p.slot none none := Changes.buf p.good (fun z _ => by rw [MachineState.getMem,m];rfl)
    have q := Changes.comp p.good h0 g.changes
    simpa using q
  · exact g.calls
#print axioms siteRun
end Alias29.Images.Ring
