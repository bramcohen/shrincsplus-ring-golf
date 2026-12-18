import Alias29RingChanges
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

structure Info where
  hdr : Word
  base : Nat
  slot : Nat
  want : Word
  guard : Word
  bound : base + 35*256 < 2^64
  good : Slot slot

def Info.serial (p : Info) (n : Nat) := BitVec.ofNat 64 (p.base+256*n)
def Frame (p : Info) (s : MachineState) :=
  s.getReg .x4 = BitVec.ofNat 64 p.base ∧ s.getReg .x29 = p.want ∧
  s.getReg .x30 = BitVec.ofNat 64 p.slot ∧ s.getReg .x31 = p.guard
structure Live (p : Info) (s : MachineState) (w : Bool) (n : Nat) (x : Node) : Prop where
  f : Frame p s
  port : Port s p.hdr
  r : s.getReg .x3 = radix w
  id : s.getReg .x28 = p.serial n
  val : NodeRegs s .x13 .x14 .x15 x
def free := [Reg.x3,.x6,.x7,.x13,.x14,.x15,.x28]
theorem Frame.keep {s t : MachineState} {p : Info} (f : Frame p s) (g : RegsPreserved free s t) : Frame p t :=
  ⟨(g _ (by decide)).trans f.1,(g _ (by decide)).trans f.2.1,
    (g _ (by decide)).trans f.2.2.1,(g _ (by decide)).trans f.2.2.2⟩

variable {p : Info} {s t : MachineState} {w : Bool} {n : Nat} {x : Node}
theorem SavedAt.transport {u : MachineState} {a : Nat} {z : Option Node} (f : SavedAt s t a z)
    (eq : u.mem = t.mem) : SavedAt s u a z := by
  cases z <;> simp only [SavedAt,AtNode,NodeAt,MachineState.getMem,eq] at * <;> exact f
theorem mark (h : Live p s w n x) (hp : s.pc = pc 193) (hn : n ≤ 35) :
    ∃ v j, Steps Sign.image s j j v ∧ j ≤ 10 ∧
      v.pc = (if n = 0 then pc 203 else pc 168) ∧ Live p v w n x ∧
      RegsPreserved free s v ∧ Changes s v p.slot (choose x (p.serial n) p.want) (choose x (p.serial n) p.guard) := by
  obtain ⟨a,k,e,ek,q,ra,ma⟩ := sibling hp h.f.2.2.1 p.good.ok h.val
  obtain ⟨b,l,f,fl,r,rb,mb⟩ := guardStore q (x:=x)
    ⟨(ra _ (by decide)).trans h.val.1,(ra _ (by decide)).trans h.val.2.1,(ra _ (by decide)).trans h.val.2.2⟩
  have g := run 202 1 loopCond (by decide) b r trivial
  let v := loopCond.res.toState b
  have rc : RegsPreserved [.x6] s v := by
    have c : RegsPreserved [.x6] b v := SymState.regsPreserved rfl b _
    exact fun z hz => (c z hz).trans ((rb z hz).trans (ra z (by simp)))
  have rd : RegsPreserved free s v := fun z hz => rc _ (by simp only [free,List.mem_cons,List.not_mem_nil,or_false] at *;tauto)
  rw [h.id,h.f.2.1] at ma
  rw [ra .x28 (by decide),ra .x31 (by decide),h.id,h.f.2.2.2] at mb
  have m := writeChanges p.good ma mb
  have safe (z : Word) (hz : z.toNat < 8192) : v.getMem z = s.getMem z := by
    have l := p.good.1
    change b.getMem z = _
    rw [mb.2 z (fun _ => .inl hz),ma.2 z (fun _ => .inl (by omega))]
  refine ⟨_,_,(e.trans f).trans g,by change k+l+1 ≤ 10;omega,?_,?_,rd,
    ⟨m.m,?_,?_⟩⟩
  · change (if (v.getReg .x4).ult (v.getReg .x28) then pc 168 else pc 203) = _
    rw [rc _ (by decide),rc _ (by decide),h.id,h.f.1]
    have := p.bound
    simp only [BitVec.ult,BitVec.toNat_ofNat,Info.serial,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  · obtain ⟨op,src,len,dst,u,y⟩ := h.port
    exact ⟨h.f.keep rd,⟨(rc _ (by decide)).trans op,(rc _ (by decide)).trans src,(rc _ (by decide)).trans len,
      (rc _ (by decide)).trans dst,(safe _ (by decide)).trans u,(safe _ (by decide)).trans y⟩,
      (rc _ (by decide)).trans h.r,(rc _ (by decide)).trans h.id,
      (rc _ (by decide)).trans h.val.1,(rc _ (by decide)).trans h.val.2.1,(rc _ (by decide)).trans h.val.2.2⟩
  · exact m.xok.transport rfl
  · exact m.yok.transport rfl
#print axioms mark
end Alias29.Images.Ring
