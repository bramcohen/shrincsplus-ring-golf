import Alias29RingChain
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

inductive Begin where
  | pair (x y : Node) (n : Nat)
  | seed (x : Node)
def Begin.degree : Begin → Nat
  | .pair _ _ n => n
  | .seed _ => 35
def Begin.first : Begin → Bool
  | .pair .. => false
  | .seed _ => true
def Begin.start (p : Info) : Begin → OracleComp HashSpec Node
  | .pair x y n => absorb chainNodeOf p.hdr (p.serial n) x y
  | .seed x => absorb seedVal p.hdr (p.serial 35) x 0
def Body (p : Info) (b : Begin) := b.start p >>= chain p b.degree b.first

def Launched (s : MachineState) : Begin → Prop
  | .pair x y _ => s.pc = pc 136 ∧ NodeRegs s .x13 .x14 .x15 x ∧ NodeRegs s .x16 .x17 .x18 y ∧
      s.getReg .x3 = 131#64
  | .seed x => s.pc = pc 100 ∧ NodeRegs s .x13 .x14 .x15 x
structure Launch (p : Info) (s : MachineState) (b : Begin) : Prop where
  data : Launched s b
  f : Frame p s
  port : Port s p.hdr
  id : s.getReg .x28 = p.serial b.degree
  hn : b.degree ≤ 35

structure Fired (p : Info) (s : MachineState) (b : Begin) (t : MachineState) (y : Node) (k n : Nat) : Prop where
  live : Live p t b.first b.degree y
  pcOk : t.pc = pc 193
  regs : RegsPreserved free s t
  changes : Changes s t p.slot none none
  calls : n = 1

variable {s t : MachineState} {p : Info} {b : Begin}
theorem fired {j aux : Nat} (l : Launch p s b)
    (h : SimRun Sign.image s (b.start p) j (Captured s p.hdr b.first j aux))
    (hj : j ≤ 34) (ha : aux ≤ 34) :
    Amt Sign.image s (b.start p) 34 (Fired p s b) := by
  refine h.conseq hj ?_
  intro v y c g _
  have r : RegsPreserved free s v := by
    intro z hz
    exact g.regs z (by simp only [free,outClob,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢;tauto)
  refine ⟨34,le_rfl,by rw [g.cost];exact hj,?_,by rw [g.cost],
    ⟨l.f.keep r,g.port,g.rad,(g.regs _ (by decide)).trans l.id,g.node⟩,g.pos,r,
    Changes.buf p.good g.frame,by rw [g.cost]⟩
  rw [g.cost]
  change aux+130 ≤ 130*1+34
  omega

theorem beginRun (l : Launch p s b) : Amt Sign.image s (b.start p) 34 (Fired p s b) := by
  cases b with
  | pair x y n =>
    obtain ⟨hp,a,c,d⟩ := l.data
    have e := absorbPair l.port a c hp d
    rw [l.id] at e
    exact fired l e (by decide) (by decide)
  | seed x =>
    obtain ⟨hp,a⟩ := l.data
    have e := absorbSeed l.port a hp
    rw [l.id] at e
    exact fired l e (by decide) (by decide)

theorem bodyRun (l : Launch p s b) :
    Amt Sign.image s (Body p b) (37*b.degree+44) (Finish p s (b.degree+1)) := by
  refine Amt.bind (beginRun l) (by omega) ?_
  intro u y k m hk f
  have ew : b.first = true → 0 < b.degree := by cases b <;> simp [Begin.first,Begin.degree]
  refine (fullChain f.live f.pcOk l.hn ew).mono (by omega) ?_
  intro v z j e _ r
  refine ⟨r.pos,r.f,r.port,r.node,transRegs f.regs r.reg,?_,r.rad,by rw [r.calls,f.calls,Nat.add_comm]⟩
  have h := Changes.comp p.good f.changes r.changes
  simpa using h
#print axioms bodyRun
end Alias29.Images.Ring
