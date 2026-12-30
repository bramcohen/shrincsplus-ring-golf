import SignLogFloorTrace2752
import SignLogLowerReturnModel2752
import SignLogOfferSupply2752
import SignLogCapLowerRows2752

/-! Count a single physical lower build, including the case of a resumed
root callback. See SignLogCapFloor2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (slots)
open SignerLog.Scan.Offers (rootAction)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

variable {l : Layer} {I : Inputs}

/-- Project the recursion of together onto the actual request. The query
permission and second model are needed only for the coupled conclusion. -/
theorem physicalFinish {H : Heap} {s : MachineState} {h : Hash} (p : Place) (at0 : AtSeek l I H s)
    (cs : Caller l I s) (shape : Shape l H none) (one : H.active = 1)
    (links : Links l H) :
    ∃ tag qs t, FinishRun l I h H s tag qs t := by
  suffices ∀ r H s, slots s ≤ r → AtSeek l I H s → Caller l I s →
      Shape l H none → H.active = 1 → Links l H →
      ∃ tag qs t, FinishRun l I h H s tag qs t from
    this (slots s) H s le_rfl at0 cs shape one links
  intro r
  induction r with
  | zero =>
    intro H s le _ cs
    exact False.elim ((Nat.not_lt_of_ge le) cs.pos)
  | succ budget ih =>
    intro H s le at0 cs shape one links
    obtain ⟨n,charge,_⟩ := commonSeek (L := L₀) h (books_true l) at0 trivial shape one links
    let start : Config := ⟨H,.seek,L₀⟩
    let last := (succ l I h)^[n] start
    let qs := trail l I h start n
    have run : ∃ t k, SearchSpan l I h last.H qs L₀ last.L s t k :=
      charge.realize (books_true l) trivial shape at0 cs
    have cost : SearchCost l H last.H L₀ last.L := charge.cost
    obtain ⟨t,k,r⟩ := run
    by_cases active : last.H.active = 1
    case neg =>
      obtain ⟨v,done⟩ := r.fail cost active
      exact ⟨none,qs,v,done⟩
    have hit := r.hit active
    obtain ⟨u,v,j,act⟩ := rootAction h hit r.caller.env r.caller.pos
    have lk : Links l last.H := charge.links
    have mine := (pairedTurn p lk hit hit act act (Side.refl l t)).2.1
    cases mode : turn last.H v with
    | done tag =>
      rw [mode] at mine
      exact ⟨tag,_,v,r.finish cost active act mine⟩
    | more =>
      rw [mode] at mine
      have first := r.repeatAt cost hit act mine
      have less : slots v ≤ budget := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le first.smaller le)
      obtain ⟨tag,rs,w,tail⟩ := ih _ _ less first.seek first.caller hit.shape active lk
      exact ⟨tag,_,w,first.append tail⟩

#print axioms physicalFinish
end Alias29.U2752.LogHeap.Logical.Traverse

namespace Alias29.U2752.SignFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (Request Report)
open Signer.Scan.Attached.Route.LowerCall (Safe)
open SignerLog.Scan.TargetStages.Retry.A5 (buildOne Shared flags)
open LogHeap.Logical (Inputs source shape_zero links_zero)
open LogHeap.Logical.Traverse (physicalFinish Won)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

theorem physicalReport {old dec s : MachineState} {p : Place} {n k : Nat} {l : Layer}
    (h : Hash) (req : Request LogCap.extra old dec p n k l s) (tab : LogCap.HasCounts s) :
    ∃ t, CountedPath h s t (LowerLeaf.All.blocks l) ∧
      Report LogCap.extra p l s t ∧ LogCap.HasCounts t ∧
      (t.getReg .x10 = 1 ∨ t.getReg .x10 = 0) := by
  obtain ⟨v,u,qs,i,build,_,out,_⟩ := buildOne h req.pc req.base req.link
  let I : Inputs := ⟨fun f j => v.getMem (source f j),s.getReg .x11⟩
  have shared : Shared l I v :=
    ⟨build.tree,fun _ _ _ _ => rfl,fun _ hf _ hj => flags out hf hj⟩
  obtain ⟨a,j,setup,empty,_,ready⟩ := build.setupSeek shared tab
  obtain ⟨cs,_⟩ := ready.caller shared req.pad
  obtain ⟨tag,rs,t,done⟩ := physicalFinish (h := h) p ready.seek cs (shape_zero l) rfl (links_zero l)
  obtain ⟨b,first,log,_⟩ := build.path
  obtain ⟨c,last,trace,_⟩ := done.path
  have path := ((counted first log).trans (counted setup empty)).trans (counted last trace)
  have frame := ready.frame.trans done.frame
  have keep := frame.frame SignerLog.Scan.Offers.extra_safe
  refine ⟨t,⟨path.span.weaken ?_,path.path⟩,?_,frame.counts tab,?_⟩
  · rw [← build.length]
    exact Nat.le_add_right _ _
  · cases tag with
    | none =>
      obtain ⟨pc,zero,sp⟩ := done.result
      exact ⟨pc,.inr (.inl zero),sp,keep,fun one => absurd (zero.symm.trans one) (by decide)⟩
    | some G =>
      have win : Won l I G t := done.result
      obtain ⟨pairs,picked,_⟩ := win.shared win p
      exact ⟨win.pc,.inl win.one,win.base,keep,fun _ =>
        ⟨frame _ (by unfold Safe; decide),pairs,picked⟩⟩
  · cases tag with
    | none =>
      obtain ⟨_,zero,_⟩ := done.result
      exact .inr zero
    | some G => exact .inl (show Won l I G t from done.result).one

#print axioms physicalReport
end Alias29.U2752.SignFloor
