import Uniform2752JoinAllocation
import Uniform2752JoinSweepCursor

/-! Fixed fields at batch entry, independent of the suspended list length. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base lists count count_le list_step list_span capacity seekPC)
open JoinNode (Parent)
open TopBatch (read w small)
open LowerFrames (modulus cap_pos)
open TopBatch.Next (Layout)
open JoinRecover (Child)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

structure Fixed (s : MachineState) (l : Layer) (j : Nat) (head : Word) : Prop where
  first : read s (base j) = start l j
  limit : read s (base j+8) = start l j+32*capacity l j
  kids : read s (base j+16) = base (2*j)
  parent : read s (base j+20) = base (j/2)
  label : read s (base (j/2)+12) = modulus l (j/2)
  header : s.getMem (w (base j+32)) = head
  out : read s (base j+48) = buffer l j
  used : read s (base j+52) = buffer l j
  stop : read s (base j+56) = buffer l j+4*capacity l j

variable {initial s : MachineState} {l : Layer} {j : Nat} {head : Word} {g : TopBatch.Next.Layout}

theorem Fixed.move (h : Fixed initial l j head) (cur : Cursor l initial j s)
    (hi : j < count l) : Fixed s l j head := by
  have := count_le l
  have lim : base (j+1) ≤ 2^24 := by unfold base;omega
  have addr : (w (base j+32)).toNat = base j+32 := small (by unfold base at lim ⊢;omega)
  have hd := cur.frames.word lim (w (base j+32)) (by rw [addr];unfold base;omega)
    (by rw [addr];unfold base;omega) (by rw [addr];unfold base;omega)
  refine ⟨?_,?_,?_,?_,?_,hd.trans h.header,?_,?_,?_⟩
  all_goals rw [cur.frames _ (by unfold base;omega) (by unfold base;omega)
    ⟨by unfold base;omega,by unfold base;omega⟩]
  all_goals
    first
    | exact h.first
    | exact h.limit
    | exact h.kids
    | exact h.parent
    | exact h.label
    | exact h.out
    | exact h.used
    | exact h.stop

theorem Fixed.parentInput (h : Fixed s l j head) (cur : Cursor l initial j s)
    (lo : 2 ≤ j) (hi : j < count l) (idx : AtIndex l j g)
    (bounds : HT3.Loop.Bounds g (base (j/2)) (modulus l (j/2))) :
    Parent g (base (j/2)) (modulus l (j/2)) s := by
  refine ⟨bounds,?_,?_,?_,?_,h.label,?_,?_,?_,?_⟩
  all_goals simp only [idx.frame,idx.cap,idx.kids,idx.out]
  all_goals first | exact cur.frame | exact cap_pos lo hi | exact h.kids | exact h.parent | exact h.out | exact h.used | exact h.stop | (unfold base;omega)

#print axioms Fixed.move
#print axioms Fixed.parentInput
end
end Alias29.U2752.JoinSweep
