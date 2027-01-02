import SignPathStages
import SignMenuRouteSeek

/-! The result dispatch, reveal and next call retain the written
path. This also holds across ring execution and owner setup. -/
namespace Alias29.U2752.Signer.Scan.Attached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open PathWire (Span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local irreducible] RingRows.price

variable {l : Layer} {k r : Nat} {ps : Lower.Pairs} {s t u : MachineState}

/-- The same run as the handoff, retaining the intermediate reveal
state and the path frame proved by the lower loop. -/
theorem Inputs.handoff_framed (a : Inputs l r k ps s) (pc : s.pc = resultPC l)
    (hit : s.getReg .x10 = 1) :
    ∃ v t n c, Steps image s n c t ∧ n ≤ stepBound l r ∧ c ≤ cycleBound l r ∧
      Lower.Output (lower l) r k ps s v ∧ HT3.PathFrame s v ∧ Span v t ∧
      Handoff l r k ps s t := by
  let b := out s (pathPC l)
  have ep : b.pc = Lower.entry (lower l) := by cases l <;> rfl
  have trail : Lower.Trail (lower l) r ps b := ⟨a.trail.child,a.trail.other,a.trail.next⟩
  obtain ⟨v,n,c,go,cap,cc,res,kept⟩ := Lower.to_reveal_framed ep a.base a.bound a.row
    a.cursor a.room a.left a.right trail a.table
  have path : Lower.Output (lower l) r k ps s v :=
    ⟨res.pc,res.base,res.strip,res.lo,res.hi,res.target,res.leafNonce,res.path,res.frame⟩
  obtain ⟨w,copy,here,x2,frame,marks⟩ := a.reveal path
  obtain ⟨t,call,jump,base,pad⟩ := advance here x2
  unfold stepBound cycleBound
  refine ⟨v,t,_,_,(((selected pc hit).trans go).trans copy).trans call,by omega,by omega,
    path,kept,?_,assemble a path frame marks jump base pad⟩
  intro x lo _
  have bounds := mark_bounds l
  refine (pad x ?_).trans (frame x (.inr (by omega)))
  rintro rfl
  exact absurd lo (by decide)

namespace Route
variable {A : Word → Prop} {old decoded : MachineState} {p : Place} {n b : Nat}

theorem row_eq (p : Place) (l : Layer) : row p l = PathWire.row p (lower l) := by
  cases l <;> rfl

theorem cursor_eq (p : Place) (l : Layer) :
    cursor p l = PathWire.start (PathWire.profile p) (lower l) := by
  have mid : depth p .ht1 = PathWire.count (PathWire.profile p) .ht1 :=
    PathWire.lower_count p .ht1
  cases l <;> simp only [cursor,PathWire.top_count,mid] <;> rfl

theorem owner_cursor (p : Place) :
    cursor p .ht0 + depth p .ht0 = PathWire.ownerStart (PathWire.profile p) := by
  rw [cursor_eq]
  rfl

/-- Only the tree's own instructions need an additional path-word
frame. The caller constructs the remaining parts of the stage. -/
theorem Report.stage (back : Report A p l s t) (support : ∀ x, A x → Retained x)
    (req : Request A old decoded p n b l s) (hit : t.getReg .x10 = 1) (body : Span s t) :
    ∃ u j c, Steps image t j c u ∧ j ≤ stepBound l (row p l) ∧ c ≤ cycleBound l (row p l) ∧
      Nonempty (PathWire.Stage p (lower l) s u) ∧ Following A old decoded p n b l u := by
  have prev := req.toSaved.move back.frame back.base
  obtain ⟨cur,pairs,pick⟩ := back.selected hit
  obtain ⟨v,u,j,c,go,cap,cycles,path,frame,after,out⟩ :=
    (pick.inputs prev (cur.trans req.cursor)).handoff_framed back.back hit
  rw [row_eq,cursor_eq] at path
  exact ⟨u,j,c,go,cap,cycles,⟨⟨t,v,pairs,prev.table,body,path,frame,after⟩⟩,advance support prev out⟩

theorem Ring.seek_path (r : Ring A old decoded p n b s) (q : Hash)
    (support : ∀ x, A x → RingRows.Storage x) :
    ∃ t, RingRows.Run q s t (RingRows.price (height p).value.toNat 44) ∧
      Search A old decoded p n b s t ∧ Span s t := by
  obtain ⟨t,run,inst,seek,frame⟩ := Stores.Menu.to_seek_path q r.parameters r.pc r.base r.height
  have storage : ∀ x, RingRows.Storage x → t.getMem x = s.getMem x :=
    fun x hx => frame x (.inl hx)
  have next := r.toSaved.move (Frame.seek support seek storage) seek.state
  exact ⟨t,run,⟨next,r,inst,seek,
    (seek.saved 0x1908 (by decide) (by decide) (by decide)).trans r.cursor,storage⟩,
    fun x lo hi => frame x (.inr ⟨lo,hi⟩)⟩

end Route
end Alias29.U2752.Signer.Scan.Attached
