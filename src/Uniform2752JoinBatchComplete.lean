import Uniform2752JoinBatchFinish

/-! Recover the actual row count from END. All filtered addresses
name slots and every internal record points to both published children. -/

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

open JoinPick (Completed RawCursor)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
open Uniform2752.JoinPartner (width)
variable {nx ny : Nat}
open TopBatch.Next (Layout)
variable {g : TopBatch.Next.Layout}
open Signer.Scan.Lower (children)
open TopBatch (Items)
open TopSeek (loc)
open HT3.Loop (Bounds refresh)
variable {orig : MachineState} {ps ts : Items} {b : Word} {r x y k : Nat}

theorem batch_result (h : Active l i init s nx ny) (idx : AtIndex l i g)
    (prior : g.r = delivered s l i)
    (input : HT3.Loop.Input g p m s)
    (done : OwnerLoop.Batch q (seekPC l) (LowerSeek.matchedIndex (seekPC l)) g p m s t ps n k)
    (chain : Chain l i s t g (g.r+n) ps) :
    Move l i s t ∧ delivered s l i ≤ delivered t l i ∧ delivered t l i ≤ 2*capacity l i ∧
    Links l i t ∧ ∃ r xs, Published l i init t r xs := by
  have pre : JoinNode.Pre g p m s :=
    ⟨input.toBounds,input.frame,input.capacity,input.kids,input.parentEq,input.modulus,input.out,
      input.empty,input.stop,input.leftStart,input.leftEnd,input.rightStart,input.rightEnd⟩
  have move := JoinNode.Transfer.internal pre input.ports (.refl _ _ _) done
  rw [idx.frame,idx.slots,idx.out,idx.cap] at move
  have lo := h.lo
  have kids := h.kids
  have hi : i < count l := by omega
  have cap : g.r ≤ capacity l i := prior.le.trans h.row.size
  have size := done.count.trans_eq idx.cap
  have num : delivered t l i = g.r+n := by
    have endEq := done.endEq
    rw [idx.frame,idx.slots] at endEq
    rw [delivered,endEq];omega
  have keep (d : Nat) (small : d ≤ 48) (al : d%4 = 0) (ne : d ≠ 4) (sep : d ≠ 44) :
      read t (base i+d) = read s (base i+d) := by
    have := count_le l
    have low : 0xc0000 ≤ start l i := (list_span hi.le).1
    have ok : TopBatch.Valid (base i+d) := by constructor <;> unfold base <;> omega
    refine (done.frame _ ok (.inr (by unfold base;omega))
      (by rw [idx.frame];omega) (by rw [idx.frame];omega)
      (.inl (by rw [idx.slots];unfold base;omega))).trans ?_
    exact HT3.Loop.complete g s _ ok (by rw [idx.frame];omega)
  refine ⟨move,by omega,by omega,?_,g.r,TopBatch.survivors ps,
    (keep 0 (by decide) (by decide) (by decide) (by decide)).trans h.row.first,?_,
    h.grow.trans prior.ge,cap,by omega,
    (keep 48 (by decide) (by decide) (by decide) (by decide)).trans h.row.out,?_,
    (TopBatch.survivors_length ps).trans (done.size.trans_eq idx.cap),?_,?_⟩
  · rintro _ z ⟨j,hj,rfl⟩
    obtain ⟨left,right⟩ := chain.edges j (by omega)
    rw [idx.slots] at left right
    exact ⟨left.mono (other_count move hi (by omega) (by omega)).ge,
      right.mono (other_count move hi kids (by omega)).ge⟩
  · rw [← idx.frame,← idx.slots];exact done.completeEq
  · rw [← idx.frame,← idx.out];exact done.used
  · rw [← idx.out];exact done.output
  · intro z hz
    obtain ⟨f,hf⟩ := survivor_mem hz
    obtain ⟨j,lt,addr⟩ := chain.ptr z (List.mem_map.mpr ⟨(z,f),hf,rfl⟩)
    exact ⟨j,by omega,by rw [addr,idx.slots]⟩

#print axioms batch_result
end
end Alias29.U2752.JoinSweep.Physical
