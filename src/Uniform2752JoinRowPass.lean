import Uniform2752JoinRowSent
import Uniform2752JoinPhysicalGrid
import Uniform2752JoinAgain

/-! Lazy mode preserves the hash ports and pass registers even when
a duplicate has been marked. A callback restores the root cursor. -/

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

open Signer.Scan.Stores.UpperOffer (regs)
open Signer.Scan.Attached.Route.LowerCall (parent)

structure Lazy (l : Layer) (s : MachineState) : Prop where
  mode : s.getReg .x7 = 0
  root : s.getReg .x6 = 0x92040
  last : s.getReg .x28 = w (base (count l-1))
  ports : TopHash.Ports s

theorem Lazy.later (h : Lazy l s) (same : RegsPreserved (.x26 :: changes) s t) :
    Lazy l t := by
  have b := h.ports
  exact ⟨(same _ (by decide)).trans h.mode,(same _ (by decide)).trans h.root,
    (same _ (by decide)).trans h.last,(same _ (by decide)).trans b.mode,
    (same _ (by decide)).trans b.src,(same _ (by decide)).trans b.bytes,
    (same _ (by decide)).trans b.dst,(same _ (by decide)).trans b.radix⟩

theorem Lazy.retry (h : Lazy l s) (again : Again q l s t)
    (root : s.getReg .x4 = s.getReg .x6) : Lazy l t ∧ AtSeek t l 1 := by
  have snap := again.done.snapshot
  have seek : (parent l).seek = seekPC l := by cases l <;> rfl
  have mode : (regs s).pass = 0 := h.mode
  have go : t.pc = seekPC l := by rw [again.next.pc,if_pos mode,seek]
  have frame : t.getReg .x4 = 0x92040 :=
    (congrArg Signer.Scan.Stores.UpperOffer.Snapshot.node snap).trans (root.trans h.root)
  exact ⟨⟨(congrArg Signer.Scan.Stores.UpperOffer.Snapshot.pass snap).trans h.mode,
    (congrArg Signer.Scan.Stores.UpperOffer.Snapshot.root snap).trans h.root,(congrArg Signer.Scan.Stores.UpperOffer.Snapshot.last snap).trans h.last,
    ⟨again.next.hash,again.next.src,again.next.len,again.next.dst,
      (congrArg Signer.Scan.Stores.UpperOffer.Snapshot.radix snap).trans h.ports.radix⟩⟩,go,frame⟩

theorem State.initial (ready : LowerFrames.Ready l s t) : State l t := by
  refine ⟨initial_rows ready,.initial ready,graph_counts (Graph.empty l t) ?_⟩
  intro j lo hi
  have empty := empty_list (ready.read j (by omega) hi) hi
  rw [delivered,empty.last];simp

theorem State.retry (h : State l s) (again : Again q l s t)
    (pos : s.getMem 0xb2008 = s.getMem 0x2008) : State l t := by
  have r := (again.restored pos).1
  exact ⟨h.rows.retry r,h.cursors.retry r,
    graph_counts (h.graph.retry again) fun _ _ hi => (r.length hi).symm⟩

theorem State.quiet (h : State l s) (mem : t.mem = s.mem) : State l t := by
  have tree := congrFun mem (0x2008 : Word)
  have same := TopBatch.read_congr mem
  have r : Restored s t := ⟨tree,fun z _ _ _ => same z,fun z _ _ _ => same z⟩
  exact ⟨h.rows.retry r,h.cursors.retry r,
    graph_counts (h.graph.move (fun z _ => congrFun mem z)) fun _ _ hi => (r.length hi).symm⟩

#print axioms State.retry
#print axioms State.initial
#print axioms Lazy.retry
end
end Alias29.U2752.JoinSweep.Physical
