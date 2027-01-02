import SignOwnerPrefixOutput

/-! Follow the retry jump from the same child and offer run, using
the original live visit to update the owner's history and tape. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open RingRows (Run)
open VisitData (region memory inv)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {entry tree old d start t v : MachineState} {h : Tree} {q : Hash}
  {p : Place} {mark : Mark} {st : St} {l g : HT3.Loop.Layout} {i n b fee : Nat}

/-- The retry inputs at the actual 0x1450 endpoint. All retained
memory is compared to the original live scan. -/
structure RetryInput (old : MachineState) (p : Place) (n b : Nat) (v : MachineState) : Prop where
  site : FailureAt v p .owner
  base : v.getReg .x2 = 0x18d0
  paid : (v.getMem 0x18d8).toNat + b = 26
  index : 0 < b → v.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n)
  keep : ∀ x, RetryWord x ∨ Bitmap.Region x ∨ region x → v.getMem x = old.getMem x

theorem Retry.input (miss : Retry h q start t fee)
    (saved : Attached.Route.Saved region old d p n b start) :
    ∃ v, Steps image t 4 4 v ∧ Run q start v fee ∧ count v = count t ∧
      Retains start v ∧ RetryInput old p n b v := by
  obtain ⟨_,v,jump,run,pc,base,_,credit,retain,frame⟩ := miss
  have atSite := saved.move frame (base.trans saved.base)
  refine ⟨v,jump,run,credit,retain,pc,atSite.base,atSite.paid,atSite.index,?_⟩
  intro x hx
  rcases hx with retry|bitmap|data
  · exact atSite.keep x (.inl retry)
  · exact atSite.keep x (.inr bitmap)
  · exact atSite.extra x data

/-- Resume the existing paid retry at the exact state reached by the
four caller instructions, without issuing another offer. -/
theorem RetryInput.resume (input : RetryInput old p n b v)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old) :
    Piece image q (Attached.Route.OwnerRetry entry q mark (memory entry mark) n b st p) v 0 :=
  live.failed_memory (VisitData.supported entry mark) input.site input.base
    input.paid input.index input.keep

/-- The original prefix charges include both children and every paid
callback. The owner history update has zero additional compression cost. -/
def Resumed (entry : MachineState) (q : Hash) (mark : Mark) (old : MachineState)
    (p : Place) (n b : Nat) (st : St) (start t : MachineState) (fee : Nat) :=
  let next := Attached.Route.OwnerRetry entry q mark (memory entry mark) n b st p
  ∃ v, Steps image t 4 4 v ∧ Run q start v fee ∧ count v = count t ∧
    Retains start v ∧ RetryInput old p n b v ∧ Piece image q next v 0 ∧
      Piece image q next start fee

theorem Retry.resume (miss : Retry h q start t fee)
    (saved : Attached.Route.Saved region old d p n b start)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old) :
    Resumed entry q mark old p n b st start t fee := by
  obtain ⟨v,jump,run,credit,retain,input⟩ := miss.input saved
  have next := input.resume live
  refine ⟨v,jump,run,credit,retain,input,next,?_⟩
  refine (run.piece (post := Eq v) rfl).bind (c := 0) ?_
  rintro _ rfl
  exact next

/-- The placement fixes the owner tree. The live context supplies the
port, return link, base register and HT0 count table. A miss now
reaches OwnerRetry from the same right-child entry as the other exits. -/
theorem Both.live (a : Both (OwnerFinish.tree (PathWire.owner (PathWire.profile p))) l g i start)
    (ctx : VisitData.OwnerLoop.Context entry tree mark old d p n b start)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old) :
    let owner := OwnerFinish.tree (PathWire.owner (PathWire.profile p))
    ∃ root t children offers, ∃ run : Passage owner q l start root t children offers,
      (Retry owner q start t (children+offers) ∧
        Resumed entry q mark old p n b st start t (children+offers)) ∨
      Rejected owner q start t (children+offers) ∨ Selected p run := by
  intro owner
  have caller : owner.link = (Attached.Route.height p).link :=
    Attached.Route.Records.caller_iff.mpr rfl
  have control : Control owner start :=
    ⟨ctx.control.ctrl,ctx.control.link.trans caller.symm,ctx.base,ctx.data.counts.1⟩
  obtain ⟨root,t,children,offers,run,branches⟩ := a.to_output control caller q
  refine ⟨root,t,children,offers,run,?_⟩
  rcases branches with miss|rest
  · exact .inl ⟨miss,miss.resume ctx.toSaved live⟩
  exact .inr rest

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
