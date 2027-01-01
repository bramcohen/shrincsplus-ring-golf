import SignLogCapLowerSaveSite2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending scanning scanPC appendPC pairPC advancePC tagPC missPC scan_call append_call)
open LogHeads.Append (parent pointer bucket Outcome)
open LogHeads.Scan (Suffix Held saved cur)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC addr)
open OwnerMatched.Meter (pending pending_label pending_bucket)
variable {l : Layer} {s t : MachineState} {j m : Nat} {a : Account}
    {x y : Word} {ans : BitVec 256}

open Signer.Scan.Attached.Route.LowerCall (Stop Again Transfer)
open Uniform2752.Digest (Place)
open OwnerMatched.Meter (moved)

open LowerFrames (count addr_nat count_le)
open OwnerMatched.Meter (stored_deep effect)
variable {b c : Nat} {h : Hash}

theorem SaveSite.save (p : Place) (site : SaveSite l a j m s)
    (data : TopHash.Parsed s t ans x y)
    (pair : j < count l / 2 → Both l a j (x,y)) :
    ∃ u cost, Steps SignerLog.image (pending l t) cost cost u ∧
      cost ≤ returnCost j (a.len j) ∧ SaveResult p l a j s u := by
  rw [returnCost]
  split
  next front =>
    have lo := site.lo
    have inner : j < count l / 2 := by
      cases l <;> simp only [count,LowerFrames.choose] <;> omega
    have parent : TopHash.parent s = s.getReg .x6 := by
      rw [site.par,site.root,show j/2 = 1 by omega]
    exact site.arena.index_return p data (by omega) site.free site.tab (site.front front).1
      site.slot (pair inner) site.ptr site.mode site.ctrl parent (site.front front).2
  next deep => exact site.deep p data (by omega) pair

theorem SaveSite.commit {initialState : MachineState} (p : Place) (site : SaveSite l a j m s)
    (data : TopHash.Parsed s t ans x y)
    (pair : j < count l / 2 → Both l a j (x,y))
    (run : FixedSegment SignerLog.image h (fun u => u = pending l t) initialState b c) :
    ∃ u, FixedSegment SignerLog.image h (fun v => v = u) initialState b (c + returnCost j (a.len j)) ∧
      SaveResult p l a j s u := by
  obtain ⟨u,k,path,cost,out⟩ := site.save p data pair
  refine ⟨u,run.bind (b' := 0) (o' := returnCost j (a.len j)) ?_,out⟩
  intro v eq
  subst v
  exact (FixedSegment.steps path (FixedSegment.next
    (post := fun w => w = u) (s := u) (h := h) rfl)).weaken le_rfl cost

#print axioms SaveSite.save
#print axioms SaveSite.commit
end Alias29.U2752.LogHeap.Meter
