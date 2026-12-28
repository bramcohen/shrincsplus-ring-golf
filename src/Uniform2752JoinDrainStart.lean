import Uniform2752JoinDrainResult

/-! Link the installed credit to a strictly positive batch handoff after any lazy-prefix retries. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Entry Pair regs Snapshot)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopCombine (Kept Valid Row Outer leftMore rightMore pointed)
open TopBatch (w read small)
open RingRows (Run)
open JoinSweep (Plan vector normalized rootTest remainingPairs stepAt)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {d s t u : MachineState} {l : Layer} {p : Place} {h : Hash} {a : Plan}
  {x y m i j : Nat} {xs ys : List Nat}

open Uniform2752.JoinProducer (Tree)
open JoinSweep (CleanHeap LeafInputs)
variable {T : Tree} {f : Tree.Prepare}

/-- The installed allowance is positive. It stays positive after every
callback that actually resumes, so the handoff never has zero slots. -/
theorem from_start (clean : CleanHeap l h T f) (inputs : LeafInputs l h s T f)
    (pc : s.pc = LowerFrames.resumePC l) (env : Environment l s) (p : Place) :
    ∃ b t n, Run h s b 0 ∧ Run h b t n ∧ Preserved s b ∧
      ((End p l b t ∧ n ≤ JoinSweep.cost clean.plan.charge (LowerFrames.count l-2) +
          (LowerFrames.offers l).toNat) ∨
        ∃ r, Handoff l h T f clean.plan r b t n (LowerFrames.offers l).toNat ∧ 0 < slots t) := by
  have z := clean.setup inputs
  obtain ⟨a,ports,port⟩ := LowerFrames.ports_run pc
  obtain ⟨b,k,c,frames,_,_,exit⟩ := LowerFrames.run port.pc
  have ready := LowerFrames.prepare port exit
  have loaded := loaded_at_root ready (z.saved b ready) z.left z.right
  have keep := prepared ready
  have link : b.getMem 0xb2000 = s.getMem 0xb2000 := by
    apply ready.mem _ (by decide) (by decide)
    right
    change LowerFrames.base (LowerFrames.length l+1) ≤ 0xb2000
    rw [LowerFrames.length_eq]
    have := LowerFrames.count_le l
    unfold LowerFrames.base
    omega
  have state : Environment l b :=
    ⟨ready.state.trans env.state,link.trans env.link,keep.counts env.tab⟩
  obtain ⟨t,n,path,exit⟩ := loaded.until_counted ⟨exit.pc,exit.root⟩ z.layer state p
  refine ⟨b,t,n,.steps (ports.trans frames),path,keep,?_⟩
  rw [initialized ready] at exit
  rcases exit with done | ⟨r,back,pos⟩
  · exact .inl done
  · rw [List.length_nil,Nat.zero_add] at back
    exact .inr ⟨r,back,pos (by cases l <;> decide)⟩

#print axioms from_start

end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
