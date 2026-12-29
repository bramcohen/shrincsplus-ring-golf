import Uniform2752JoinBatchChain
import Uniform2752JoinBatchWired

/-! A twin flag write is at offset 24. The links in an older record
are at offset 16 and remain intact regardless of the hash reply. -/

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

theorem Edges.insert {ans : BitVec 256} (e : Edges l i orig s g n)
    (wired : Wired l i orig s g) (bounds : Bounds g p m)
    (live : HT3.Loop.Live g p m n s ps x y)
    (out : OwnerMatched.Inserted b r s t ans n m)
    (left : Point l (delivered orig l) (2*i) (s.getReg .x17))
    (right : Point l (delivered orig l) (2*i+1) (s.getReg .x18)) :
    Edges l i orig t g (n+1) := by
  obtain ⟨table,pos,room⟩ := live.table bounds
  have := g.array.2
  have baseEq : (TopHash.start s).toNat = g.a := by rw [JoinBand.base bounds live,small (by omega)]
  have frame := table.before
  have high := table.count
  have low : 0xc0000 ≤ g.a := by
    have := wired.kids
    rw [wired.idx.slots]
    exact (list_span (by omega : i ≤ count l)).1
  intro j lt
  by_cases eq : j = n
  · subst j
    have kids := wired.kids
    have lo := wired.lo
    have lh := left.entry (by omega) (wired.graph.bound _ (by omega) (by omega))
    have rh := right.entry kids (wired.graph.bound _ (by omega) kids)
    have restore (v : Word) (h : v.toNat+32 ≤ 0x1000000) :
        (v.truncate 32).zeroExtend 64 = v := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
      change v.toNat % 2^32 = v.toNat
      exact Nat.mod_eq_of_lt (by omega)
    simp only [children,← pos,out.record.left,out.record.right,restore _ lh.2.1,restore _ rh.2.1]
    exact ⟨left,right⟩
  have addr : (w (g.a+32*j)+16).toNat = g.a+32*j+16 := by
    rw [show w (g.a+32*j)+16 = w (g.a+32*j+16) from bv_ofNat_add _ _,small (by omega)]
  have same : t.getMem (w (g.a+32*j)+16) = s.getMem (w (g.a+32*j)+16) := by
    refine out.mem _ (.inr (by omega)) (by intro h;rw [h] at addr;omega) (.inl (by omega)) ?_
    intro z hz h
    have old := table.old hz
    have val := congrArg BitVec.toNat h.symm
    rw [BitVec.toNat_add_of_lt (by change (HT3.Matched.old s z).toNat + 24 < 2^64;omega)] at val
    have : (24 : Word).toNat = 24 := rfl
    omega
  simp only [children,same]
  exact e j (by omega)

theorem Chain.insert (h : Chain l i orig s g n ps) (wired : Wired l i orig s g)
    (bounds : Bounds g p m) (live : HT3.Loop.Live g p m n s ps x y)
    (saved : OwnerLoop.Appended q b r s t n m)
    (left : Point l (delivered orig l) (2*i) (s.getReg .x17))
    (right : Point l (delivered orig l) (2*i+1) (s.getReg .x18)) :
    Chain l i orig t g (n+1) (refresh t ps (g.a+32*n)) := by
  obtain ⟨u,ins,_,save⟩ := saved.prior
  have room := (live.table bounds).2.2
  have next := h.edges.insert wired bounds live ins left right
  refine ⟨h.low.trans (by omega),by omega,
    next.move (by omega) bounds.aligned.2 (JoinBand.use_band bounds live ins save),?_⟩
  intro z hz
  rw [HT3.Loop.refresh_pointers,List.mem_append,List.mem_singleton] at hz
  rcases hz with old|last
  · obtain ⟨j,lt,eq⟩ := h.ptr z old
    exact ⟨j,by omega,eq⟩
  exact ⟨n,by omega,last⟩

#print axioms Chain.insert
end
end Alias29.U2752.JoinSweep.Physical
