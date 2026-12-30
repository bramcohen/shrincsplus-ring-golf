import ReaderRoundDirect2752

/-! Synchronize all selected HT3 cells on the installed signer. See ReaderRoundCells2752.md. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open SignerLog.HT3Clear (restricted returnedPC silentSim restrictedTrace)
open SignerLog.HT3Walk (liveCall liveBlocks InList Records source_mem listStart listEnd)
open Signer.SaveTop (source ptr)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

open Uniform2752.Asked (calls)
open SignerLog.Scan.TargetStages.Issue (complete_same_hash)

def chooseSlots (T : Leaves) : OracleComp HashSpec Selection := do
  let (y,o) ← firstSlots T emptyHalf
  match o with
  | .picked _ _ => pure (y.q.head?.map (fun p => (retryHeap y,p)))
  | .retry x => retryChoice T x

variable {ls : List Leaf} {s t : MachineState} {h : Hash} {n : Nat} {qs : List Query}

theorem selectSlots (seek : sign_retrySeek ls s) :
    SimRun restricted s (chooseSlots (triples ls)) (rootBound + retrySteps)
      (fun z o _ => SelectTerminal z o) := by
  unfold chooseSlots
  have first := directSlots liveBlocks liveCall (triples ls) (x := emptyHalf) seek.1.1
  refine sign_bind_flat (first.inv (firstSlotsIndex _)) ?_
  rintro z ⟨y,o⟩ c ⟨⟨ro,hit⟩,idx⟩ _
  cases o with
  | retry x =>
    exact retrySlots (ro.sign_retryAt seek.1.2 seek.2.1 seek.2.2) idx
  | picked a b =>
    obtain ⟨p,hp,pair⟩ := hit
    have saved := sign_saved_out seek.1.2 ro
    have term : TopCall.Terminal 0x5808 z (some (a.val.setWidth 128,b.val.setWidth 128)) :=
      ro.2.2.2
    dsimp only
    rw [hp]
    refine (SimRun.of_steps_val _ (Steps.refl z)).conseq (Nat.zero_le _) ?_
    rintro w v d ⟨rfl,rfl,_⟩ _
    refine ⟨⟨_,term,rfl⟩,saved,?_⟩
    intro v e
    cases Option.some.inj e
    exact pair

def SelectedResult (t : MachineState) (o : Selection) : Prop :=
  t.getReg .x10 = (if o.isSome then 1 else 0) ∧
    ∀ v, o = some v → SlotPair t v.1 v.2

theorem selectReturn (seek : sign_retrySeek ls s) :
    SimRun restricted s (chooseSlots (triples ls)) (rootBound + retrySteps + 10)
      (fun t o _ => returnedPC t ∧ SelectedResult t o) := by
  refine (selectSlots seek).then_steps_var (M := 10) ?_
  rintro z o c ⟨⟨x,term,flag⟩,saved,pair⟩ _
  obtain ⟨t,n,steps,le,out⟩ := liveCall.finish term saved
  refine ⟨n,n,t,le,steps,out.pc.trans (by decide),?_,?_⟩
  · rw [out.flag,flag]
  · intro v e
    obtain ⟨l,r,u,mem,rows⟩ := pair v e
    exact ⟨(out.regs .x17 (by decide)).trans l,(out.regs .x18 (by decide)).trans r,
      ⟨u,out.mem.trans mem,rows⟩⟩

theorem TopCompletion.selection (a : TopCompletion ls s h t n qs) :
    qs = calls h (chooseSlots (triples ls)) ∧
      SelectedResult t (evalWithAnswerFn h (chooseSlots (triples ls))) := by
  have sim := silentSim (selectReturn a.seek) (fun _ _ _ post => post.1)
  obtain ⟨c,pc,post⟩ := sim.eval h
  obtain ⟨k,_,path,trace⟩ := restrictedTrace h s (rootBound + retrySteps + 10)
  rw [Signer.HT3Marks.Ordered.simCalls sim h] at trace
  obtain ⟨eq,_,log⟩ := complete_same_hash a.path a.trace (.inl a.done) path trace (.inl pc)
  exact ⟨log,eq.symm ▸ post⟩

variable {ms : List Leaf} {u v : MachineState} {g : Hash} {k : Nat} {rs : List Query}

theorem sharedSlots (a : TopCompletion ls s h t n qs) (b : TopCompletion ms u g v k rs)
    (input : triples ls = triples ms) (same : ∀ q ∈ qs, q ∈ rs → h q = g q)
    (hit : t.getReg .x10 = 1) :
    ∃ H p, SlotPair t H p ∧ SlotPair v H p := by
  obtain ⟨qa,fa,pa⟩ := a.selection
  obtain ⟨qb,_,pb⟩ := b.selection
  rw [qa,qb,input] at same
  obtain ⟨_,out⟩ := sharedCalls h g (chooseSlots (triples ms)) same
  rw [input,out] at fa pa
  cases e : evalWithAnswerFn g (chooseSlots (triples ms)) with
  | none =>
    rw [fa,e] at hit
    exact False.elim ((by decide : (0 : Word) ≠ 1) hit)
  | some w => exact ⟨w.1,w.2,pa w e,pb w e⟩

theorem topSourceDeterminism (a : TopCompletion ls s h t n qs) (b : TopCompletion ms u g v k rs)
    (input : triples ls = triples ms) (same : ∀ q ∈ qs, q ∈ rs → h q = g q)
    (hit : t.getReg .x10 = 1) (records : Records t) (left : InList t 2 (t.getReg .x17))
    (right : InList t 3 (t.getReg .x18)) :
    ∀ j, 2 ≤ j → j < 824 → source t j = source v j ∧
      t.getMem (source t j) = v.getMem (source v j) ∧
      t.getMem (source t j + 8) = v.getMem (source v j + 8) := by
  obtain ⟨_,_,x,y⟩ := sharedSlots a b input same hit
  exact x.sources y records left right

#print axioms selectSlots
#print axioms selectReturn
#print axioms TopCompletion.selection
#print axioms sharedSlots
#print axioms topSourceDeterminism
end Alias29.U2752.Top.Mem
