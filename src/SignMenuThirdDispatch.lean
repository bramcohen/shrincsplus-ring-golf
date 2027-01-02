import SignOwnerThirdPacket
import SignSaltMenus

/-! Dispatch the third menu from the recorded walk, without a separate
partner or table hypothesis. Search can stop immediately before a
possible pair HASH or proceed through insertion. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
open Owner (Height Target)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Height} {s t u : MachineState} {x : Word} {k f z len o : Nat}

variable {A : Word → Prop} {old d v w y : MachineState} {p : Place} {n b : Nat} {q : Hash}
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

private theorem keepFlags
    (keep : ∀ x : Word, 0x80000 ≤ x.toNat → x.toNat < 0x100000 → t.getMem x = s.getMem x)
    (remaining : ∀ i, 2 < i → i < h.count → Menu.Clear i s) :
    ∀ i, 2 < i → i < h.count → Menu.Clear i t := by
  intro i pos lim j hj
  have count : h.count ≤ 64 := by cases h <;> decide
  have range : (Menu.flag (128*i+j)).toNat = 0x80000 + 64*(128*i+j) + 56 := by
    rw [Menu.flag,Menu.ptr,atByte,BitVec.toNat_add,BitVec.toNat_ofNat,
      show (56 : Word).toNat = 56 from rfl,Nat.mod_eq_of_lt
      (show 0x80000 + 64*(128*i+j) < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  exact (keep _ (by omega) (by omega)).trans (remaining i pos lim j hj)

structure ThirdState (A : Word → Prop) (old d : MachineState) (p : Place)
    (n b : Nat) (v t : MachineState) : Prop extends Saved A old d p n b t where
  walkFrame : WalkFrame A v t
  owner_inputs : OwnerInputs v t
  cursor : t.getMem 0x1908 = HT3.dst (Route.cursor p .ht0 + depth p .ht0)
  remaining : ∀ i, 2 < i → i < (Route.height p).count → Menu.Clear i t
  root : t.getReg .x6 = 0x101040
  pass : t.getReg .x7 = 0
  radix : t.getReg .x27 = 131

structure ThirdDispatch (A : Word → Prop) (old d : MachineState) (p : Place)
    (n b : Nat) (q : Hash) (s v t : MachineState) (o : Nat) (u : MachineState) : Prop
    extends ThirdState A old d p n b v u where
  source : Third A old d p n b q s v t
  returned : ∃ x k f z len, Target (Route.height p) x k f z len o ∧
    ThirdReturn (Route.height p) f z len o t
  revisit : o = 0 → ThirdPair (Route.height p) q t
  steps : Steps image t (thirdSteps o) (thirdSteps o) u
  decision : ThirdDecision (Route.height p) o t u
  choice : u.pc = (Route.height p).seek ∨ ThirdCall (Route.height p) q (d.getMem 4320) u

theorem Third.dispatch (r : Third A old d p n b q s v t) (support : ∀ x, A x → Retained x) :
    ∃ u o, ThirdDispatch A old d p n b q s v t o u := by
  obtain ⟨m,l,j,k,f,z,len,o,prior,visit,_,_,_,out,back⟩ := r.trace
  have revisit (again : o = 0) : ThirdPair (height p) q t :=
    (prior.revisit visit again).returned visit.target again visit.twin visit.entry out
  obtain ⟨u,steps,c⟩ := back.dispatch visit.target (fun again => (revisit again).start)
  have frame := WalkFrame.outside support c.regs c.outside
  have saved := r.toSaved.move frame.frame (frame.base.trans r.base)
  have state : ThirdState A old d p n b v u :=
    ⟨saved,r.walkFrame.trans frame,r.owner_inputs.trans (fun x hx => c.outside x (by omega)),
      (c.outside _ (by decide)).trans r.cursor,
      keepFlags (fun x _ hi => c.outside x (by omega)) r.remaining,
      (c.regs _ (by decide)).trans back.root,(c.regs _ (by decide)).trans back.pass,
      (c.regs _ (by decide)).trans back.radix⟩
  refine ⟨u,o,state,r,⟨_,_,_,_,_,visit.target,back⟩,revisit,steps,c,?_⟩
  rcases c.branch with ⟨_,pc,_⟩|⟨_,_,pc,_⟩|⟨again,same,_⟩
  · exact .inl pc
  · exact .inl pc
  · have position : t.getMem 0x2008 = d.getMem 4320 :=
      out.position.trans ((out.fixed visit.entry _ (by decide)).symm.trans
        (r.fields _ (by unfold Fields; decide)))
    exact .inr ((revisit again).call c back out.ports position again same)

theorem Search.third_dispatch (r : Search A old d p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    Piece image q (fun u => ∃ t o, ThirdDispatch A old d p n b q s v t o u) v 148 := by
  refine PaidSign.Piece.bind (c := 0) (r.third q support) ?_
  intro t out
  obtain ⟨u,o,after⟩ := out.dispatch support
  exact ⟨_,.steps after.steps (.next ⟨t,o,after⟩)⟩

private theorem ThirdJoined.walkFrame (out : ThirdJoined h q s t)
    (support : ∀ x, A x → Retained x) : WalkFrame A s t := by
  refine ⟨out.inserted.regs _ (by decide),out.inserted.regs _ (by decide),
    out.keep _ (by decide),out.keep _ (by decide),?_⟩
  intro x hx
  apply out.keep
  rcases hx with (retry|high)|history|extra|counter|fields
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at retry
    rcases retry with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · omega
  · unfold Bitmap.Region at history; omega
  · have := support x extra
    unfold Retained at this; omega
  · simp only [Counter,List.mem_cons,List.not_mem_nil,or_false] at counter
    rcases counter with rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases fields with data|data|rfl
    · omega
    · omega
    · decide

structure ThirdFinished (A : Word → Prop) (old d : MachineState) (p : Place)
    (n b : Nat) (q : Hash) (s v t u : MachineState) : Prop extends ThirdState A old d p n b v u where
  outcome : (∃ o, ThirdDispatch A old d p n b q s v t o u ∧ u.pc = (Route.height p).seek) ∨
    ∃ w, ThirdDispatch A old d p n b q s v t 0 w ∧ ThirdCall (Route.height p) q (d.getMem 4320) w ∧
      OwnerLoop.Run q w u 1 64 ∧ ThirdJoined (Route.height p) q w u

theorem ThirdDispatch.finish (a : ThirdDispatch A old d p n b q s v t o w)
    (support : ∀ x, A x → Retained x) :
    ∃ u, ThirdFinished A old d p n b q s v t u := by
  rcases a.choice with pc|call
  · exact ⟨w,a.toThirdState,.inl ⟨o,a,pc⟩⟩
  · have again : o = 0 := by
      rcases a.decision.branch with ⟨_,pc,_⟩|⟨e,_⟩|⟨e,_⟩
      · exact False.elim ((show (height p).seek ≠ loc (height p).seek 90 by
          cases height p <;> decide) (pc.symm.trans call.pc))
      · exact e
      · exact e
    subst o
    obtain ⟨u,run,out⟩ := call.run
    have frame := out.walkFrame support
    have saved := a.toSaved.move frame.frame (frame.base.trans a.base)
    have state : ThirdState A old d p n b v u :=
      ⟨saved,a.walkFrame.trans frame,a.owner_inputs.trans (fun x hx => out.keep x (by omega)),
        (out.keep _ (by decide)).trans a.cursor,
        keepFlags (fun x lo hi => out.keep x (by omega)) a.remaining,
        (out.inserted.regs _ (by decide)).trans a.root,out.pass,out.inserted.controls.2.2.1⟩
    exact ⟨u,state,.inr ⟨w,a,call,run,out⟩⟩

/-- The exact execution starts at the very same third return. A hit
uses 72 instructions and 219 cycles, including one HASH. -/
theorem ThirdFinished.path (a : ThirdFinished A old d p n b q s v t u) :
    ∃ j k, OwnerLoop.Run q t u j k ∧ OwnerInputs t u ∧
      ((j = 0 ∧ (k = 21 ∨ k = 25)) ∨ (j = 1 ∧ k = 89)) := by
  rcases a.outcome with ⟨o,c,_⟩|⟨w,c,_,run,out⟩
  · refine ⟨0,thirdSteps o,.steps q c.steps,fun x hx => c.decision.outside x (by omega),
      .inl ⟨rfl,?_⟩⟩
    unfold thirdSteps
    split <;> simp
  · exact ⟨1,89,(OwnerLoop.Run.steps q c.steps).trans run,
      fun x hx => (out.keep x (by omega)).trans (c.decision.outside x (by omega)),.inr ⟨rfl,rfl⟩⟩

theorem Third.finish (r : Third A old d p n b q s v t) (support : ∀ x, A x → Retained x) :
    ∃ u, ThirdFinished A old d p n b q s v t u := by
  obtain ⟨_,_,a⟩ := r.dispatch support
  exact a.finish support

theorem ThirdFinished.run (a : ThirdFinished A old d p n b q s v t u) :
    ∃ j ≤ 1, RingRows.Run q t u j ∧ OwnerInputs t u := by
  obtain ⟨j,k,run,keep,cost⟩ := a.path
  exact ⟨j,by omega,run.replay RingRows.Run.steps RingRows.Run.hash RingRows.Run.trans,keep⟩

theorem Search.third_finished (r : Search A old d p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    Piece image q (fun u => ∃ t, ThirdFinished A old d p n b q s v t u) v 149 := by
  refine PaidSign.Piece.bind (c := 1) (r.third q support) ?_
  intro t visit
  obtain ⟨u,out⟩ := visit.finish support
  obtain ⟨j,k,run,_,cost⟩ := out.path
  have step : Piece image q (Eq u) t 1 := ⟨k,run.segment.weaken (by omega) le_rfl⟩
  refine PaidSign.Piece.bind (c := 0) step ?_
  rintro _ rfl
  exact ⟨0,.next ⟨t,out⟩⟩

end Alias29.U2752.Signer.Scan.Attached.Route
