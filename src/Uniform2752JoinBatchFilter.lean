import Uniform2752JoinBatchRows
import Uniform2752JoinTipSend

/-! A completed tip stores only addresses of issued entries, even if
every record has been flagged. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000


variable {l : Layer} {s t : MachineState} {j i n : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus AnyAdded)
open JoinPick (changes)

open Signer.Scan.Attached.Route.LowerCall.Physical (Graph Point bump)
open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Same step_any)
open LowerFrames (seekPC)
open Signer.Scan.RingRows (Run)
open TopSeek (loc)

open Signer.Scan.Attached.Route.LowerCall (Again)
open JoinBand (Band)
open JoinLoop (Updated fieldNat)
variable {q : Hash} {u : MachineState} {m a p : Nat}

open Signer.Scan.Attached.Route.LowerCall.Batch (Listed Grid)
open Uniform2752.Digest (Place)
variable {init : MachineState} {xs ys : List Nat}

open TopBatch (survivors tipItems Items FinishedAt)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (tips_mem)

theorem survivor_mem {items : Items} {v : Nat} (h : v ∈ survivors items) :
    ∃ f, (v,f) ∈ items := by
  induction items with
  | nil => simp [survivors] at h
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [survivors] at h
    split at h
    · rcases List.mem_cons.mp h with rfl|tail
      · exact ⟨b,List.mem_cons_self⟩
      obtain ⟨f,hf⟩ := ih tail
      exact ⟨f,List.mem_cons_of_mem _ hf⟩
    obtain ⟨f,hf⟩ := ih h
    exact ⟨f,List.mem_cons_of_mem _ hf⟩

theorem tip_result {pair next : Word}
    (size : delivered init l i ≤ capacity l i)
    (tip : TopBatch.Tip s (base i) (start l i) (capacity l i) (buffer l i))
    (out : FinishedAt pair next s t (base i) (start l i) (capacity l i) (buffer l i)) :
    delivered t l i = capacity l i ∧
    Published l i init t (capacity l i) (survivors (tipItems s (start l i) (capacity l i))) := by
  have same (k : Nat) (small : k ≤ 48) (al : k%4 = 0) (ne : k ≠ 44) :
      read t (base i+k) = read s (base i+k) := by
    have := tip.apart
    have := tip.room
    exact out.words _ (tip.base.valid (by omega) al) (by omega) (by omega) (.inl (by omega))
  have count : delivered t l i = capacity l i := by
    rw [delivered,same 4 (by decide) (by decide) (by decide),tip.last]
    omega
  refine ⟨count,(same 0 (by decide) (by decide) (by decide)).trans tip.first,out.complete,size,
    le_rfl,count.ge,(same 48 (by decide) (by decide) (by decide)).trans tip.out,
    out.used,(TopBatch.survivors_length _).trans (TopBatch.item_count _ _ _).le,out.data,?_⟩
  intro x hx
  obtain ⟨f,hf⟩ := survivor_mem hx
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hf
  have : v = x := congrArg Prod.fst eq
  obtain ⟨j,hj,form⟩ := tips_mem hv
  exact ⟨j,by rwa [count],congrArg w (this.symm.trans form)⟩

#print axioms tip_result
end
end Alias29.U2752.JoinSweep.Physical
