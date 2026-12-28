import Uniform2752JoinIssued
import Uniform2752JoinPaths

/-! A lazy match has a complete callback trail even though none of
the child arrays has been filtered or marked complete yet. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Uniform2752.JoinProducer (Tree)
open JoinSweep (Issued AllSaved Covered Plan)
open Stores.UpperOffer (Entry)
open LowerFrames (seekPC)
open TopSeek (loc)
open LowerSeek (matchedIndex)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {l : Layer} {s : MachineState} {j : Nat} {x : Word}
  {q : Hash} {T : Tree} {f : Tree.Prepare} {plan : Plan}

theorem lazy_entry (saved : AllSaved plan l q s T f) (lo : 2 ≤ j)
    (hi : j < LowerFrames.count l) (slot : Issued s l j x) : Entry x := by
  obtain ⟨i,lt,rfl⟩ := slot
  have e := (saved j lo hi).state.expose
  have := e.size.trans e.bound
  have low : 0xc0000 ≤ JoinSweep.start l j := (LowerFrames.list_span hi.le).1
  have al := JoinSweep.start_align hi
  have bound := JoinSweep.room hi
  unfold JoinSweep.buffer at bound
  rw [Entry,TopBatch.small (by omega)]
  omega

theorem lazy_stop (p : Place) (saved : AllSaved plan l q s T f) (cov : Covered s l)
    (ctrl : s.getReg .x3 = 0xb2000) (pc : s.pc = (parent l).base)
    (left : Issued s l 2 (s.getReg .x17)) (right : Issued s l 3 (s.getReg .x18)) :
    Stop p l s := by
  have hi : 3 < LowerFrames.count l := by cases l <;> decide
  refine ⟨ctrl,.inr pc,fun _ _ => ⟨lazy_entry saved (by omega) (by omega) left,
    lazy_entry saved (by omega) hi right⟩,?_⟩
  intro _ _ _
  obtain ⟨pairs,seg⟩ := Batch.trace_at (points := Issued s l) (p := p) (l := l)
    (s := s) (j := 1) (z := (s.getReg .x17,s.getReg .x18))
    (fun j lo hi _ slot => slot.valid hi (saved j lo hi).state.expose)
    (fun _ lo hi _ slot => slot.children saved cov lo hi)
    le_rfl le_rfl (Batch.route_start p l).1 left right
  obtain ⟨ps,a,b,tr,lists⟩ := seg.links
  exact ⟨ps,a,b,tr,lists⟩

#print axioms lazy_stop
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
