import ReaderRoundStep2752

/-! Synchronize any finite number of lower callbacks. See ReaderRounds2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer resultPC)
open Signer.Scan.Attached.Route.LowerCall (parent slots Safe)
open Signer.Scan.Stores.UpperOffer (query regs)
open Signer.Scan.Stores.UpperOffer.Callback (Veto)
open SignerLog.Scan.Offers (RootAction rootAction sameCallback)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {I : Inputs} {h g : Hash} {H G K : Heap}
    {s t u v a b c z : MachineState} {j k n m : ℕ}
    {qs rs xs ys : List Query}

inductive Rounds (l : Layer) (I : Inputs) (h : Hash) :
    Heap → MachineState → Option Heap → List Query → Prop
  | last {H s G qs v tag} (first : OneRound l I h H s G qs v (.done tag)) :
      Rounds l I h H s tag qs
  | more {H s G qs v tag rs} (first : OneRound l I h H s G qs v .more)
      (tail : Rounds l I h G v tag rs) : Rounds l I h H s tag (qs ++ rs)

variable {tag tag' : Option Heap}

theorem Rounds.sync (left : Rounds l I h H s tag qs) (right : Rounds l I g H a tag' rs)
    (sd : Side l s a) (common : SharedAnswers h g qs rs) : qs = rs ∧ tag = tag' := by
  induction left generalizing a tag' rs with
  | last first =>
    cases right with
    | last other =>
      obtain ⟨_,eq,result,_⟩ := first.sync other sd common
      exact ⟨eq,Turn.done.inj result⟩
    | more other _ =>
      have mode := (first.sync other sd
        (fun q l r => common q l (List.mem_append_left _ r))).2.2.1
      cases mode
  | more first tail ih =>
    cases right with
    | last other =>
      have mode := (first.sync other sd
        (fun q l r => common q (List.mem_append_left _ l) r)).2.2.1
      cases mode
    | more other rest =>
      obtain ⟨eq,trace,_,nextSide⟩ := first.sync other sd common.first
      cases eq
      cases trace
      obtain ⟨suffix,tagEq⟩ := ih rest (nextSide rfl) common.last
      exact ⟨by rw [suffix],tagEq⟩

structure CompletedRounds (l : Layer) (I : Inputs) (h : Hash) (H : Heap)
    (s : MachineState) (tag : Option Heap) (qs : List Query) (t : MachineState) : Prop where
  rounds : Rounds l I h H s tag qs
  physical : FinishRun l I h H s tag qs t

theorem realizeRounds {H : Heap} {s : MachineState} (h : Hash) (p : Place) (seek : AtSeek l I H s) (cs : Caller l I s)
    (shape : Shape l H none) (one : H.active = 1) (links : Links l H) :
    ∃ tag qs t, CompletedRounds l I h H s tag qs t := by
  obtain ⟨n,charge,_⟩ := commonSeek (L := L₀) h (books_true l) seek trivial shape one links
  let start : Config := ⟨H,.seek,L₀⟩
  let last := (succ l I h)^[n] start
  let qs := trail l I h start n
  obtain ⟨t,k,r⟩ := charge.realize (books_true l) trivial shape seek cs
  have cost : SearchCost l H last.H L₀ last.L := charge.cost
  have search : RoundSearch l I h H last.H s t qs :=
    ⟨n,charge.done,charge.early,rfl,rfl,_,r.frame⟩
  by_cases active : last.H.active = 1
  case neg =>
    obtain ⟨v,done⟩ := r.fail cost active
    have step : OneRound l I h H s last.H qs v (.done none) :=
      ⟨t,qs,[],search,.miss active,(List.append_nil _).symm⟩
    exact ⟨none,qs,v,.last step,done⟩
  have hit := r.hit active
  obtain ⟨u,v,j,act⟩ := rootAction h hit r.caller.env r.caller.pos
  let calls := qs ++ [query (parent l) t]
  have step : OneRound l I h H s last.H calls v (turn last.H v) :=
    ⟨t,qs,_,search,.hit hit act,rfl⟩
  have result : Response l I h u v (turn last.H v) := (pairedTurn p charge.links hit hit act act (Side.refl l t)).2.1
  cases mode : turn last.H v with
  | done tag =>
    rw [mode] at step result
    exact ⟨tag,calls,v,.last step,r.finish cost active act result⟩
  | more =>
    rw [mode] at step result
    have first := r.repeatAt cost hit act result
    obtain ⟨tag,rs,w,tail⟩ :=
      realizeRounds h p first.seek first.caller hit.shape active charge.links
    exact ⟨tag,calls ++ rs,w,.more step tail.rounds,first.append tail.physical⟩
termination_by slots s
decreasing_by exact first.smaller

#print axioms Rounds.sync
#print axioms realizeRounds
end Alias29.U2752.LogHeap.Logical.Traverse
