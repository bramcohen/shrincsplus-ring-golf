import Alias29RingMark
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
variable {p : Info} {s t u : MachineState} {w : Bool} {n : Nat} {x y : Node}
theorem transRegs (a : RegsPreserved free s t) (b : RegsPreserved free t u) : RegsPreserved free s u :=
  fun z h => (b z h).trans (a z h)

theorem skip (l : Live p s w (n+1) x) (hp : s.pc = pc 168) :
    ∃ t, Steps Sign.image s 1 1 t ∧ t.pc = pc 169 ∧ Live p t w n x ∧ RegsPreserved free s t ∧ t.mem = s.mem := by
  have e := run 168 1 advance (by decide) s hp trivial
  have a : RegsPreserved free s (advance.res.toState s) := SymState.regsPreserved rfl _ _
  refine ⟨_,e,rfl,⟨l.f.keep a,⟨l.port.op,l.port.src,l.port.len,l.port.dst,l.port.a,l.port.b⟩,l.r,?_,
    ⟨l.val.1,l.val.2.1,l.val.2.2⟩⟩,a,rfl⟩
  change s.getReg .x28 + 18446744073709551360#64 = _
  rw [l.id,Info.serial,Info.serial,show p.base + 256 * (n+1) = p.base + 256*n + 256 by omega,
    BitVec.ofNat_add (x:=p.base+256*n),BitVec.add_assoc,show BitVec.ofNat 64 256 + 18446744073709551360#64 = 0#64 from rfl,
    BitVec.add_zero]

def action (p : Info) (w : Bool) (n : Nat) (x : Node) :=
  absorb (nextVal w) p.hdr (p.serial n) x 0
structure Descend (p : Info) (s : MachineState) (n : Nat) (x : Node) (u : MachineState) (y : Node) (cost blocks : Nat) : Prop where
  pos : u.pc = pc 193
  data : Live p u false n y
  reg : RegsPreserved free s u
  changes : Changes s u p.slot (choose x (p.serial (n+1)) p.want) (choose x (p.serial (n+1)) p.guard)
  calls : blocks = 1

theorem descend (l : Live p s w (n+1) x) (hp : s.pc = pc 193) (hn : n+1 ≤ 35) :
    Amt Sign.image s (action p w n x) 37 (Descend p s n x) := by
  obtain ⟨t,j,st,hj,q,b,rt,mt⟩ := mark l hp hn
  obtain ⟨v,tv,pv,d,rv,mv⟩ := skip b q
  have run := absorbOne d.port d.val pv d.r
  rw [d.id] at run
  have rr := transRegs rt rv
  have mm : Changes s v p.slot (choose x (p.serial (n+1)) p.want) (choose x (p.serial (n+1)) p.guard) :=
    ⟨fun z hz => by rw [MachineState.getMem,mv];exact mt.m z hz,mt.xok.transport mv,mt.yok.transport mv⟩
  change Amt Sign.image s (action p w n x) (11+26) _
  refine Amt.steps (st.trans tv) (by omega : j+1 ≤ 11) (by omega) ?_
  refine run.conseq (by decide) ?_
  intro u y c h _
  have r : RegsPreserved free v u := by
    intro z hz
    exact h.regs z (by simp only [free,outClob,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢;tauto)
  refine ⟨26,le_rfl,by rw [h.cost];decide,by rw [h.cost];decide,by rw [h.cost],h.pos,
    ⟨d.f.keep r,h.port,h.rad,(h.regs _ (by decide)).trans d.id,h.node⟩,transRegs rr r,?_,by rw [h.cost]⟩
  exact Changes.comp p.good mm (Changes.buf p.good h.frame)
#print axioms descend
end Alias29.Images.Ring
