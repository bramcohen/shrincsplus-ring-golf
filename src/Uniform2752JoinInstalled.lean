import Uniform2752JoinSides

/-! A single initial check suffices to run the suspended nonroot
producer in mode one. The children need only their completed first
slots here. Their ordered output arrays are used in the next loop. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (header)
open Uniform2752.JoinClean (pack)
open Uniform2752.JoinReuse (Pair)
open JoinLoop (fieldNat)
open TopSeek (field loc)
open TopBatch (w)
open Signer.Scan.RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 19000

variable {q : Hash}

structure Installed (z : Job q) (s : MachineState) : Prop where
  ctl : Control s z.d z.cap z.k (w (header (z.tree.producer z.index) (pack 0 0)))
    (z.tree.producer z.index).tree
  left : Resident s z.d z.cap z.m (field s 16) z.l
  right : Resident s z.d z.cap z.m (field s 16+64) z.r

variable {z : Job q} {s t : MachineState} {b : Word} {out : List Pair}

theorem Installed.move (h : Installed z s) (keep : Stable s t z.d z.cap) :
    Installed z t := by
  refine ⟨h.ctl.move keep,?_,?_⟩
  · rw [h.ctl.children keep];exact h.left.move h.ctl keep
  · rw [h.ctl.children keep];exact h.right.move h.ctl keep

theorem Installed.static (h : Installed z s) (st : z.atSeek s out) :
    Static z s out.length := by
  have ctl := h.ctl
  obtain ⟨le,step⟩ := st.bounds
  have left := h.left.bound
  have right := h.right.bound
  have fit : fieldNat s 0+1 < 2^32 := by omega
  obtain ⟨geo,drawn,other⟩ := resident_geometry h.left h.right ctl.mode (by omega)
  have nr : TopSeek.root s = false := by simp [TopSeek.root,ctl.ne]
  have low := ctl.before
  refine ⟨⟨ctl.frame.align,ctl.frame.hi⟩,ctl.frame.lo,nr,ctl.internal,ctl.mode,
    ctl.stop st.count le,fit,geo,drawn,other,h.left.served ctl _,h.right.served ctl _,
    ?_,?_,low,ctl.aligned,ctl.space,ctl.ready st.count⟩
  · unfold Beyond
    have := h.left.localBase
    omega
  · unfold Beyond
    have := h.right.localBase
    omega

theorem Installed.layout (h : Installed z s) : Layout z s :=
  fun keep st => (h.move keep).static st

theorem Installed.finish (h : Installed z s) (site : LowerSeek.Site b)
    (pc : s.pc = b) (state : z.atSeek s out) :
    ∃ t, Run q s t (z.list.length-out.length) ∧ Stable s t z.d z.cap ∧
      Installed z t ∧ t.pc = loc b (LowerSeek.matchedIndex b+60) ∧
      Linked t z.d z.k z.l z.r z.value z.list ∧
      (TopHash.slot t).toNat = z.d+32*z.list.length ∧ out.length ≤ z.list.length := by
  obtain ⟨t,path,keep,done,size⟩ := JoinPick.finish site pc h.layout state
  have index : LowerSeek.fullIndex b = LowerSeek.matchedIndex b+60 := by
    unfold LowerSeek.fullIndex LowerSeek.matchedIndex
    split <;> rfl
  exact ⟨t,path,keep,h.move keep,by rw [done.pc,index],done.data,done.count,size⟩

#print axioms Installed.layout
#print axioms Installed.finish
end
end Alias29.U2752.JoinPick
