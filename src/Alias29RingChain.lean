import Alias29RingDescent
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
end Alias29.Images.Ring
