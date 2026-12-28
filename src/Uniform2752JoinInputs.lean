import Uniform2752JoinProgress

/-! Input arrays and their label slots lie above the output allocation.
A comparison can touch USED and output pointers. During insertion,
the two old links need a separate preservation argument. -/

namespace Alias29.U2752.JoinAction
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore Uniform2752.JoinBatch
open TopBatch (Output read Valid)
open TopBatch.Next (Layout Frame)
open JoinRecover (Child)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000

local instance inputEq : DecidableEq Body := Classical.typeDecidableEq _

def Later (g : TopBatch.Next.Layout) (s t : MachineState) :=
  ∀ z, g.d+4*g.cap ≤ z → Valid z → read t z = read s z

def Located (g : TopBatch.Next.Layout) (c : Child) :=
  c.start%4 = 0 ∧ g.d+4*g.cap ≤ c.start ∧ c.start+32*(slots c).length ≤ 2^24

def Links (g : TopBatch.Next.Layout) (s t : MachineState) :=
  ∀ i < g.r, ∀ off : Nat, off = 16 ∨ off = 20 →
    read t (g.a+32*i+off) = read s (g.a+32*i+off)

variable {g : TopBatch.Next.Layout} {s t : MachineState} {c : Child} {a : Model g}
  {d m : Nat} {xs : List Nat}

theorem later_of_frame (f : Frame g s t) : Later g s t := by
  intro z hz v
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  exact f z v (by omega) (.inr hz)

theorem later_of_keep {p : Nat} (h : HT3.Loop.Bounds g p m) (f : HT3.Loop.Keep g s t) :
    Later g s t := by
  intro z hz v
  obtain ⟨lo,_,up⟩ := h.parent
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  exact f z v (.inr (by omega)) (by omega) (by omega) (.inr hz)

theorem links_of_frame (f : Frame g s t) : Links g s t := by
  intro i hi off ho
  have := g.frame.2.2
  have := g.children.2
  obtain ⟨al,room⟩ := g.slots
  have := g.array.2
  apply f
  · exact ⟨by omega,by omega⟩
  · omega
  · left;omega

theorem Later.output (f : Later g s t) (h : TopBatch.Output s d xs)
    (bounds : d%4 = 0 ∧ g.d+4*g.cap ≤ d ∧ d+4*xs.length ≤ 2^24) :
    TopBatch.Output t d xs := by
  induction xs generalizing d with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨al,lo,hi⟩ := bounds
    rw [List.length_cons] at hi
    exact ⟨(f d lo ⟨al,by omega⟩).trans h.1,ih h.2 ⟨by omega,by omega,by omega⟩⟩

theorem ChildOutput.move (h : ChildOutput s d c m) (f : Later g s t)
    (loc : Located g c)
    (bounds : d%4 = 0 ∧ g.d+4*g.cap ≤ d ∧ d+4*(values c).length ≤ 2^24) :
    ChildOutput t d c m := by
  refine ⟨f.output h.data (by simpa only [values,addresses,refs,List.length_map] using bounds),?_⟩
  intro k hk
  obtain ⟨al,lo,hi⟩ := loc
  exact (f _ (by omega) ⟨by omega,by omega⟩).trans (h.labels k hk)

theorem Inputs.move (h : Inputs a s) (left : Located g a.left) (right : Located g a.right)
    (f : Later g s t) (links : Links g s t) : Inputs a t := by
  refine ⟨h.left.move f left (by rw [← a.align.rows];exact g.left),
    h.right.move f right (by rw [← a.align.cols];exact g.right),?_⟩
  intro i hi
  have lt : i < g.r := a.align.prior.symm ▸ hi
  rw [links i lt 16 (.inl rfl),links i lt 20 (.inr rfl)]
  exact h.old i hi

theorem Inputs.turn (h : Inputs a s) (left : Located g a.left) (right : Located g a.right)
    (f : Frame g s t) : Inputs a t :=
  h.move left right (later_of_frame f) (links_of_frame f)

#print axioms Inputs.turn
end
end Alias29.U2752.JoinAction
