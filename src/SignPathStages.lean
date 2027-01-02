import SignPathPads

/-! Collect the four checked walks that precede owner search. Separate
the tree body frame from the subsequent reveal and call instructions. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Layer Pairs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-- The entire path section of the packer's inputs, including unused slots. -/
def Span (s t : MachineState) :=
  ∀ x : Word, 0x70d80 ≤ x.toNat → x.toNat < 0x710e0 → t.getMem x = s.getMem x

variable {d s t u : MachineState} {p : Place} {k r : Nat} {ps : Pairs}

theorem Span.trans (a : Span s t) (b : Span t u) : Span s u :=
  fun x lo hi => (b x lo hi).trans (a x lo hi)

theorem Span.keeps (f : Span s t) (k : Nat) : Keeps k s t := by
  intro j _
  have e : (addr (slot j)).toNat = 0x70000 + 24*(144+(slot j).val) := by
    rw [addr,HT3.word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have g : (addr (slot j) + 8).toNat = (addr (slot j)).toNat + 8 := by
    rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
  exact Prod.ext (f (addr (slot j)) (by omega) (by omega))
    (f (addr (slot j)+8) (by omega) (by omega))

theorem Span.pads (f : Span s t) : SamePads s t := same_of_range f

/-- One selected lower tree, from its call site to the following
call. The intermediate states are the result PC and reveal PC. -/
structure Stage (p : Place) (l : Layer) (s t : MachineState) where
  first : MachineState
  last : MachineState
  pairs : Pairs
  table : PathData.Table first
  body : Span s first
  path : Lower.Output l (row p l) (start (profile p) l) pairs first last
  frame : HT3.PathFrame first last
  reveal : Span last t

theorem Stage.pads {l : Layer} (a : Stage p l s t) : SamePads s t :=
  (a.body.pads.trans (same_of_frame a.frame)).trans a.reveal.pads

/-- The four walks before the owner path, with the frame from ring
entry to the current point in owner search. -/
structure Prior (p : Place) (d s : MachineState) where
  call2 : MachineState
  call1 : MachineState
  call0 : MachineState
  ring : MachineState
  table : PathData.Table d
  top : HT3.Output p.2.2.2.val d call2
  frame : HT3.PathFrame d call2
  two : Stage p .ht2 call2 call1
  one : Stage p .ht1 call1 call0
  zero : Stage p .ht0 call0 ring
  tail : Span ring s

namespace Prior
variable (w : Prior p d s)

def move (f : Span s t) : Prior p d t :=
  ⟨w.call2,w.call1,w.call0,w.ring,w.table,w.top,w.frame,
    w.two,w.one,w.zero,w.tail.trans f⟩

include w in
theorem pads : SamePads d s :=
  ((((same_of_frame w.frame).trans w.two.pads).trans w.one.pads).trans w.zero.pads).trans w.tail.pads

def first (l : Layer) := Lower.byLayer l w.two.first w.one.first w.zero.first
def last (l : Layer) := Lower.byLayer l w.two.last w.one.last w.zero.last
def pairs (l : Layer) := Lower.byLayer l w.two.pairs w.one.pairs w.zero.pairs

theorem lowerTable (l : Layer) : PathData.Table (w.first l) := by
  cases l
  · exact w.two.table
  · exact w.one.table
  · exact w.zero.table

theorem lowerRun (l : Layer) :
    Lower.Output l (row p l) (start (profile p) l) (w.pairs l) (w.first l) (w.last l) := by
  cases l
  · exact w.two.path
  · exact w.one.path
  · exact w.zero.path

theorem gap3 : Span w.call2 (w.first .ht2) := w.two.body
theorem gap2 : Span (w.last .ht2) (w.first .ht1) := w.two.reveal.trans w.one.body
theorem gap1 : Span (w.last .ht1) (w.first .ht0) := w.one.reveal.trans w.zero.body
theorem gap0 : Span (w.last .ht0) s := w.zero.reveal.trans w.tail

def complete (out : OwnerPath.Output (owner (profile p)) r (ownerStart (profile p)) ps s t) :
    Walk p t :=
  ⟨d,w.call2,w.first,w.last,w.pairs,s,ps,r,w.table,w.lowerTable,w.top,w.lowerRun,out,
    w.gap3.keeps _,w.gap2.keeps _,w.gap1.keeps _,w.gap0.keeps _⟩

theorem frames (out : OwnerPath.Output (owner (profile p)) r (ownerStart (profile p)) ps s t) :
    (w.complete out).Frames := by
  refine ⟨w.frame,?_,w.gap3.pads,w.gap2.pads,w.gap1.pads,w.gap0.pads⟩
  intro l
  cases l
  · exact w.two.frame
  · exact w.one.frame
  · exact w.zero.frame

end Prior
end Alias29.U2752.Signer.Scan.PathWire
