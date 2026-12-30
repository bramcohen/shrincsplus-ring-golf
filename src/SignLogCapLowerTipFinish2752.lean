import SignLogCapLowerSaveSite2752
import SignLogCapLowerSaved2752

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
open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
open LowerFrames (tipPC)

theorem SaveSite.finish_tip (h : Hash) (site : SaveSite l a j m s)
    (tip : count l / 2 ≤ j) (pc : s.pc = tipPC l) (ready : TopHash.TipReady s) :
    ∃ t, FixedSegment SignerLog.image h (fun u => u = t) s
      (blocks l) (103+7*a.len j) ∧ Returned l s t ∧ Arena l (a.bump j) t := by
  have deep : 4 ≤ j := by
    cases l <;> simp only [count,LowerFrames.choose] at tip <;> omega
  have hi := site.hi.trans_le (count_le l)
  have low : (s.getReg .x4).toNat < 0xc0000 := by
    rw [site.ptr,addr_nat hi.le,LowerFrames.base]
    omega
  have below : TopHash.parent s ≠ s.getReg .x6 := by
    rw [site.par,site.root]
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [addr_nat (by omega : j/2 ≤ 1984),addr_nat (by decide : 1 ≤ 1984),
      LowerFrames.base,LowerFrames.base] at h
    omega
  obtain ⟨t,v,path,draw,out⟩ := OwnerMatched.Meter.leaf_deep h pc ready site.tab site.mode below
  have e := effect site.tab site.mode draw.frame out
  have arena := site.arena.deep deep site.hi site.free site.tab site.base site.slot
    low site.mode draw.frame (by intro inner; omega) out
  exact ⟨_,path,returned_deep e site.hi site.base site.slot site.free,arena⟩

#print axioms SaveSite.finish_tip
end Alias29.U2752.LogHeap.Meter
