import SignLogCapLowerCommit2752
import SignLogCapLowerRowRun2752
import SignLogCapLowerOrdered2752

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
open TopSeek (stateAddr)
open TopSeek.Deep (Changed)
variable {i v : Nat} {w : Word}

theorem SaveSite.changed (site : SaveSite l a i m s)
    (valid : Account.Valid l (a.scan i v)) (change : Changed s t w) :
    SaveSite l (a.scan i v) i m t := by
  have hi := site.hi.trans_le (count_le l)
  have low : (stateAddr s).toNat < 0xc0000 := by
    rw [stateAddr,site.ptr,BitVec.toNat_add,addr_nat hi.le,LowerFrames.base]
    change (0x92000 + 64*i + 24) % 2^64 < 0xc0000
    omega
  have keep : t.getMem (s.getReg .x4) = s.getMem (s.getReg .x4) := by
    apply change.keep
    unfold stateAddr
    intro eq
    have bad := (BitVec.add_right_inj (s.getReg .x4)).mp ((BitVec.add_zero _).trans eq)
    exact absurd bad (by decide)
  obtain ⟨tab,par⟩ := table_changed site.hi site.ptr site.par change site.tab
  refine ⟨site.arena.changed change low valid rfl,site.lo,site.hi,site.free,tab,?_,?_,
    change.frame.trans site.ptr,(change.regs .x7 (by decide)).trans site.mode,
    (change.regs .x3 (by decide)).trans site.ctrl,(change.regs .x6 (by decide)).trans site.root,
    par,?_⟩
  · rw [TopHash.start,change.frame,keep]; exact site.base
  · rw [TopHash.slot,change.frame,keep]; exact site.slot
  · intro front
    refine ⟨(site.front front).1,?_⟩
    rw [← (site.front front).2,change.frame,pointer,pointer,
      WordMem.getWord32_eq,WordMem.getWord32_eq,change.keep]
    have := site.lo
    rw [stateAddr,site.ptr]
    rcases show i = 2 ∨ i = 3 by omega with rfl|rfl <;> decide

#print axioms SaveSite.changed
end Alias29.U2752.LogHeap.Meter
