import SignLogA5SignFull2752
import SignLogHeapEndUnique2752

/-! HT3 on the installed signer. See ReaderRoundTop2752.md. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Uniform2752.Asked (calls)
open SignerLog.HT3Clear (restricted returnedPC silentSim restrictedTrace)
open SignerLog.HT3Walk (liveCall)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix complete_same_hash)
open Signer.Scan (chosenPair)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

theorem sharedCalls {α : Type} (h g : Hash) (p : OracleComp HashSpec α)
    (same : ∀ q ∈ calls h p, q ∈ calls g p → h q = g q) :
    calls h p = calls g p ∧ evalWithAnswerFn h p = evalWithAnswerFn g p := by
  induction p using OracleComp.inductionOn with
  | pure a => exact ⟨rfl,rfl⟩
  | query_bind q k ih =>
    have eq := same q (List.mem_cons_self ..) (List.mem_cons_self ..)
    change ∀ r ∈ q :: calls h (k (h q)), r ∈ q :: calls g (k (g q)) → h r = g r at same
    change q :: calls h (k (h q)) = q :: calls g (k (g q)) ∧
      evalWithAnswerFn h (k (h q)) = evalWithAnswerFn g (k (g q))
    rw [eq] at same ⊢
    obtain ⟨tail,out⟩ := ih (g q) fun r a b =>
      same r (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b)
    exact ⟨congrArg (List.cons q) tail,out⟩

def TopResult (t : MachineState) (o : Option (Tree × Tree)) : Prop :=
  t.getReg .x10 = (if o.isSome then 1 else 0) ∧
    ∀ ab, o = some ab → chosenPair t =
      ((KeygenTie.narrow (scanFull.pair ab)).1.setWidth 129,
       (KeygenTie.narrow (scanFull.pair ab)).2.setWidth 129)

variable {ls : List Leaf} {s t : MachineState} {h : Hash} {n : Nat} {qs : List Query}

theorem topSim (seek : sign_retrySeek ls s) :
    SimRun restricted s (fullPass (triples ls)) (rootBound + retrySteps + 10)
      (fun t o _ => returnedPC t ∧ TopResult t o) := by
  refine (sign_terminal seek).then_steps_var (M := 10) ?_
  rintro z o c ⟨term,sv⟩ _
  obtain ⟨t,n,steps,le,out⟩ := liveCall.finish term sv
  refine ⟨n,n,t,le,steps,out.pc.trans (by decide),?_,?_⟩
  · cases o <;> exact out.flag
  · rintro ab rfl
    have pair : TopCall.pair z = KeygenTie.narrow (scanFull.pair ab) := term.2.2.2.2
    have same : TopCall.pair t = TopCall.pair z := by
      unfold TopCall.pair TopCall.node
      rw [out.regs .x17 (by decide),out.regs .x18 (by decide)]
      simp only [MachineState.getMem,out.mem]
    change ((TopCall.pair t).1.setWidth 129,(TopCall.pair t).2.setWidth 129) = _
    rw [same,pair]

structure TopCompletion (ls : List Leaf) (s : MachineState) (h : Hash)
    (t : MachineState) (n : Nat) (qs : List Query) : Prop where
  seek : sign_retrySeek ls s
  path : Prefix SignerLog.image h returnedPC s t n
  trace : TracePrefix h returnedPC s t n qs
  done : returnedPC t

theorem completeTop (seek : sign_retrySeek ls s) (h : Hash) :
    ∃ t n, TopCompletion ls s h t n (calls h (fullPass (triples ls))) ∧
      TopResult t (evalWithAnswerFn h (fullPass (triples ls))) := by
  have sim := silentSim (topSim seek) (fun _ _ _ post => post.1)
  obtain ⟨c,pc,post⟩ := sim.eval h
  obtain ⟨n,_,path,trace⟩ := restrictedTrace h s (rootBound + retrySteps + 10)
  rw [Signer.HT3Marks.Ordered.simCalls sim h] at trace
  exact ⟨_,n,⟨seek,path,trace,pc⟩,post⟩

theorem TopCompletion.result (a : TopCompletion ls s h t n qs) :
    qs = calls h (fullPass (triples ls)) ∧
      TopResult t (evalWithAnswerFn h (fullPass (triples ls))) := by
  obtain ⟨u,k,b,post⟩ := completeTop a.seek h
  obtain ⟨eq,_,log⟩ := complete_same_hash a.path a.trace (.inl a.done) b.path b.trace (.inl b.done)
  exact ⟨log,eq.symm ▸ post⟩

theorem topRoundDeterminism {ms : List Leaf} {u v : MachineState} {g : Hash}
    {k : Nat} {rs : List Query} (a : TopCompletion ls s h t n qs)
    (b : TopCompletion ms u g v k rs) (input : triples ls = triples ms)
    (same : ∀ q ∈ qs, q ∈ rs → h q = g q) :
    qs = rs ∧ evalWithAnswerFn h (fullPass (triples ls)) =
      evalWithAnswerFn g (fullPass (triples ms)) ∧
    t.getReg .x10 = v.getReg .x10 ∧ (t.getReg .x10 = 1 → chosenPair t = chosenPair v) := by
  obtain ⟨qa,fa,pa⟩ := a.result
  obtain ⟨qb,fb,pb⟩ := b.result
  rw [qa,qb,input] at same
  obtain ⟨log,out⟩ := sharedCalls h g (fullPass (triples ms)) same
  rw [input] at qa fa pa ⊢
  rw [out] at fa pa
  refine ⟨qa.trans (log.trans qb.symm),out,fa.trans fb.symm,?_⟩
  intro hit
  cases e : evalWithAnswerFn g (fullPass (triples ms)) with
  | none => rw [fa,e] at hit; exact False.elim ((by decide : (0 : Word) ≠ 1) hit)
  | some ab => exact (pa ab e).trans (pb ab e).symm

#print axioms sharedCalls
#print axioms topSim
#print axioms completeTop
#print axioms TopCompletion.result
#print axioms topRoundDeterminism
end Alias29.U2752.Top.Mem
