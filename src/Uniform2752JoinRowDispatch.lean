import Uniform2752JoinRowGraph
import Uniform2752JoinTipSeek

/-! Execute the installed seek and tip paths for arbitrary hash replies. -/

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

theorem Write.prepend {u : MachineState} (h : Write u t) (same : Same s u) :
    Write s t := by
  have first : TopHash.start u = TopHash.start s := by
    rw [TopHash.start,TopHash.start,same.base,same.mem]
  have pos : TopHash.slot u = TopHash.slot s := by
    rw [TopHash.slot,TopHash.slot,same.base,same.mem]
  refine ⟨h.frame.trans same.base,?_,h.first.trans first,h.last.trans (by rw [pos]),
    h.tree.trans (same.mem _),?_⟩
  · intro r hr
    exact (h.regs r hr).trans (same.keep.regs r
      (fun m => hr (List.mem_cons_of_mem _ (List.mem_append_left _ m))))
  · intro z ok ne far
    exact (h.keep z ok (by rwa [same.base]) (by rwa [first,pos])).trans (same.mem z)

theorem dispatch_tip_mode (q : Hash) (lo : 2 ≤ i) (hi : i < count l)
    (cut : count l/2 ≤ i) (cur : Focus s i) (row : RowFrame l i s)
    (free : delivered s l i < capacity l i) (pc : s.pc = seekPC l) :
    ∃ t, Run q s t (blocks l) ∧ t.pc = OwnerMatched.destination (seekPC l) (Signer.Scan.Attached.Route.LowerCall.Tip.matched l)
      (s.getReg .x7) ∧ Write s t := by
  obtain ⟨lay,_⟩ := row.layout cur lo hi cut
  have nf : TopSeek.full s = false := by
    cases e : TopSeek.full s
    · rfl
    · have := (row.at_capacity hi ⟨pc,cur.frame⟩).mp e
      omega
  obtain ⟨u,path,here,reg,keep⟩ := (LowerFrames.site l).seek pc
    ⟨lay.ready.nodeFrame.align,lay.ready.nodeFrame.hi⟩
  simp only [LowerSeek.seekPC,lay.nonroot,nf,lay.leaf,Bool.false_eq_true,if_false,if_true] at here
  have same : Same s u := ⟨reg,keep⟩
  have eq (z : Nat) : read u z = read s z := by rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,same.mem]
  have row' := row.copy (t := u) ⟨hi,fun z _ _ _ => eq z,eq _,same.mem _⟩
  have cur' : Focus u i :=
    ⟨reg.trans cur.frame,(keep.regs _ (by decide)).trans cur.root,
      (keep.regs _ (by decide)).trans cur.ports.mode,(keep.regs _ (by decide)).trans cur.ports.src,
      (keep.regs _ (by decide)).trans cur.ports.bytes,(keep.regs _ (by decide)).trans cur.ports.dst,
      (keep.regs _ (by decide)).trans cur.ports.radix⟩
  obtain ⟨r,b⟩ := row'.layout cur' lo hi cut
  have tab := row'.table cur' cut hi r b (by rw [delivered,eq];exact free)
  obtain ⟨v,t,go,f,first,pos,_,add,_⟩ := step_any q here r.ready tab
  refine ⟨t,by simpa only [Nat.zero_add] using Run.trans (.steps path) go,?_,
    (Write.tip f first pos add cur' hi row').prepend same⟩
  rw [add.pc,f.regs .x7 (by decide),keep.regs .x7 (by decide)]

theorem dispatch_tip (q : Hash) (lo : 2 ≤ i) (hi : i < count l)
    (cut : count l/2 ≤ i) (cur : Focus s i) (row : RowFrame l i s)
    (free : delivered s l i < capacity l i) (pc : s.pc = seekPC l) (mode : s.getReg .x7 = 0) :
    ∃ t, Run q s t (blocks l) ∧ t.pc = loc (seekPC l) 18 ∧ Write s t := by
  simpa only [OwnerMatched.destination,mode,if_true] using
    dispatch_tip_mode q lo hi cut cur row free pc

#print axioms dispatch_tip
end
end Alias29.U2752.JoinSweep.Physical
