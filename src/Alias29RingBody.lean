import Alias29RingMark
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme
open FieldTree.Sr (Amt)
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
section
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
end

section
structure ResultNode where
  final : Node
  sibling : Option Node
  guard : Option Node

def takeLast (p : Info) (n : Nat) (x : Node) (z : ResultNode) : ResultNode :=
  ⟨z.final,z.sibling.or (choose x (p.serial n) p.want),z.guard.or (choose x (p.serial n) p.guard)⟩

def chain (p : Info) : Nat → Bool → Node → OracleComp HashSpec ResultNode
  | 0,_,x => pure (takeLast p 0 x ⟨x,none,none⟩)
  | n+1,w,x => action p w n x >>= fun y => takeLast p (n+1) x <$> chain p n false y

structure Finish (p : Info) (s : MachineState) (n : Nat) (t : MachineState) (y : ResultNode) (cost blocks : Nat) : Prop where
  pos : t.pc = pc 203
  f : Frame p t
  port : Port t p.hdr
  node : NodeRegs t .x13 .x14 .x15 y.final
  reg : RegsPreserved free s t
  changes : Changes s t p.slot y.sibling y.guard
  rad : t.getReg .x3 = 131#64
  calls : blocks = n

variable {s t : MachineState} {p : Info} {w : Bool} {n : Nat} {x : Node}
theorem mapped {α β : Type} {i : OracleComp HashSpec α} {k l : Nat}
    {P : MachineState → α → Nat → Nat → Prop} {Q : MachineState → β → Nat → Nat → Prop}
    (h : Amt Sign.image s i k P) (f : α → β) (le : k ≤ l)
    (r : ∀ u a j b, P u a j b → Q u (f a) j b) :
    Amt Sign.image s (f <$> i) l Q := by
  refine (SimRun.map f h).conseq le ?_
  rintro u a c ⟨y,⟨j,hj,h1,h2,h3,h4⟩,rfl⟩ _
  exact ⟨j,hj.trans le,h1,h2,h3,r _ _ _ _ h4⟩

theorem fullChain (l : Live p s w n x) (hp : s.pc = pc 193) (hn : n ≤ 35) (hw : w = true → 0 < n) :
    Amt Sign.image s (chain p n w x) (37*n+10) (Finish p s n) := by
  induction n generalizing s x w with
  | zero =>
    obtain ⟨u,j,r,b,q,y,z,m⟩ := mark l hp hn
    rw [chain]
    change Amt Sign.image s _ (10+0) _
    refine Amt.steps r b b (Amt.pure ?_)
    have eq : w = false := by cases w <;> first | rfl | exact False.elim (by have := hw rfl;omega)
    subst w
    exact ⟨q,y.f,y.port,y.val,z,m,y.r,rfl⟩
  | succ n ih =>
    rw [chain]
    refine Amt.bind (descend l hp hn) (by omega) ?_
    intro u a k b hk d
    refine mapped (ih d.data d.pos (by omega) (by simp)) _ (by omega) ?_
    intro v z j m f
    refine ⟨f.pos,f.f,f.port,f.node,transRegs d.reg f.reg,Changes.comp p.good d.changes f.changes,f.rad,?_⟩
    rw [f.calls,d.calls,Nat.add_comm]
#print axioms fullChain
end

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
