import SignLogCapLowerIndexReturn2752
import SignLogCapLowerDeepArena2752
import SignLogCapLowerCredit2752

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
structure SaveSite (l : Layer) (a : Account) (j m : Nat) (s : MachineState) : Prop where
  arena : Arena l a s
  lo : 2 ≤ j
  hi : j < count l
  free : a.len j < capacity l j
  tab : HT3.Matched.Table s (a.len j) m
  base : TopHash.start s = lists l j
  slot : TopHash.slot s = record l j (a.len j)
  ptr : s.getReg .x4 = addr j
  mode : s.getReg .x7 = 0
  ctrl : s.getReg .x3 = 0xb2000
  root : s.getReg .x6 = addr 1
  par : TopHash.parent s = addr (j/2)
  front : j < 4 → m ≤ 128 ∧ pointer s (s.getReg .x4 + 8) = heads l j

theorem SaveSite.deep (p : Place) (site : SaveSite l a j m s)
    (data : TopHash.Parsed s t ans x y) (deep : 4 ≤ j)
    (pair : j < count l / 2 → Both l a j (x,y)) :
    ∃ u cost, Steps SignerLog.image (pending l t) cost cost u ∧ cost ≤ 7*a.len j+10 ∧
      SaveResult p l a j s u := by
  have hi := site.hi.trans_le (count_le l)
  have low : (s.getReg .x4).toNat < 0xc0000 := by
    rw [site.ptr,addr_nat hi.le,LowerFrames.base]
    omega
  have below : TopHash.parent t ≠ t.getReg .x6 := by
    have gap : 0x2060 ≤ (s.getReg .x4 + 16).toNat := by
      rw [BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 16 < 2^64; omega)]
      change 0x2060 ≤ (s.getReg .x4).toNat + 16
      have := site.tab.space.nodeFrame.lo
      omega
    have par : TopHash.parent t = TopHash.parent s := by
      rw [TopHash.parent,TopHash.parent,data.regs .x4 (by decide),data.mem _ (.inr gap)]
    rw [par,site.par,data.regs .x6 (by decide),site.root]
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [addr_nat (by omega : j/2 ≤ 1984),addr_nat (by decide : 1 ≤ 1984),
      LowerFrames.base,LowerFrames.base] at h
    omega
  obtain ⟨u,c,run,le,out⟩ := stored_deep l (moved site.tab data.toFrame)
    ((data.regs .x7 (by decide)).trans site.mode) below
  have e := effect site.tab site.mode data.toFrame out
  have arena := site.arena.deep deep site.hi site.free site.tab site.base site.slot
    low site.mode data.toFrame (by rw [data.left,data.right]; exact pair) out
  exact ⟨_,_,run,le,.inr ⟨returned_deep e site.hi site.base site.slot site.free,
    arena,by intro h; omega⟩⟩

#print axioms SaveSite.deep
end Alias29.U2752.LogHeap.Meter
