import Uniform2752JoinInitJob

/-! The header and output words needed at full are already present
before completing the lazy list. Only END comes from the final count. -/

namespace Alias29.U2752.JoinNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch.Next (Layout)
open TopBatch (read w small Valid)
open JoinPick (Stable Control)
open JoinAction (Later)
open TopSeek (stateAddr)
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 17000

structure Pre (g : TopBatch.Next.Layout) (p k : Nat) (s : MachineState) : Prop extends HT3.Loop.Bounds g p k where
  frame : s.getReg .x4 = w g.f
  capacity : 0 < g.cap
  kids : read s (g.f+16) = g.kids
  parentEq : read s (g.f+20) = p
  modulus : read s (p+12) = k
  out : read s (g.f+48) = g.d
  empty : read s (g.f+52) = g.d
  stop : read s (g.f+56) = g.d+4*g.cap
  leftStart : read s (g.kids+48) = g.l
  leftEnd : read s (g.kids+52) = g.row g.m
  rightStart : read s (g.kids+112) = g.q
  rightEnd : read s (g.kids+116) = g.col g.n

variable {s t : MachineState} {g : TopBatch.Next.Layout} {k p : Nat}

theorem Pre.preserve (h : Pre g p k s) (st : Stable s t g.a g.cap)
    (z : Nat) (valid : Valid z) (lo : z+4 ≤ 0x2000 ∨ 0x2060 ≤ z)
    (away : z+4 ≤ g.f ∨ (g.f+8 ≤ z ∧ z+4 ≤ g.f+24) ∨ g.f+32 ≤ z)
    (sep : z+4 ≤ g.a ∨ g.d+4*g.cap ≤ z) :
    read t z = read s z := by
  have := h.space
  have := h.aligned.1
  have := h.aligned.2
  have := g.array.2
  have := g.children.2
  have := g.frame.2.2
  have base : (s.getReg .x4).toNat = g.f := by rw [h.frame,small (by omega)]
  have pos : (stateAddr s).toNat = g.f+24 := by
    rw [stateAddr,BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat+24 < 2^64;omega),base]
    rfl
  have addr : (alignToDword (w z)).toNat = z-z%8 := by
    rw [alignToDword_toNat,small (by have := valid.2;omega)]
  have := valid.1
  have old : t.getMem (alignToDword (w z)) = s.getMem (alignToDword (w z)) := by
    apply st.keep
    · omega
    · intro e;rw [e] at addr;omega
    · intro e;rw [e] at addr;omega
    · omega
  rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,old]

theorem Pre.later (h : Pre g p k s) (st : Stable s t g.a g.cap) : Later g s t := by
  have := h.parent.1
  have := h.parent.2.2
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  intro z lo valid
  exact h.preserve st z valid (by omega) (.inr (.inr (by omega))) (.inr lo)

theorem Pre.move (h : Pre g p k s) (st : Stable s t g.a g.cap) : Pre g p k t := by
  have := h.parent.1
  have := h.parent.2.1
  have := h.parent.2.2
  have := g.frame.2.1
  have := g.frame.2.2
  have := g.children.1
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  refine ⟨h.toBounds,st.frame.trans h.frame,h.capacity,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [h.preserve st _ ⟨by omega,by omega⟩ (by omega) (by omega) (.inl (by omega))]
  all_goals
    first
    | exact h.kids
    | exact h.parentEq
    | exact h.modulus
    | exact h.out
    | exact h.empty
    | exact h.stop
    | exact h.leftStart
    | exact h.leftEnd
    | exact h.rightStart
    | exact h.rightEnd

#print axioms Pre.move
#print axioms Pre.later
end Alias29.U2752.JoinNode
