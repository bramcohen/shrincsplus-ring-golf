import SignLogCapLowerScanLinks2752
import SignLogCapLowerTable2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (count seekPC)
open OwnerMatched.Meter (pending resumed)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {l : Layer} {s t u : MachineState} {a : Account} {i m : ℕ}

theorem Forest.hash (f : Forest l a s) (out : TopHash.Frame s t) : Forest l a t := by
  refine f.move ?_ f.valid rfl
  intro j lo hi x hx
  have high : j < count l := by omega
  have ok := room_live high (f.valid.length _ lo high) hx
  have b := ok.bounds high
  exact out.mem _ (.inr (by rw [ok.middle high]; omega))

theorem Forest.store (f : Forest l a s) (lo : 2 ≤ i) (hi : i < count l)
    (free : a.len i < capacity l i) (space : TopHash.Space s)
    (slot : TopHash.slot s = record l i (a.len i))
    (pair : i < count l / 2 → Both l a i (s.getReg .x17,s.getReg .x18)) :
    Forest l (a.bump i) (pending l s) := by
  refine f.extend (pending_keeps f.valid hi free slot space) free ?_
  intro inner
  rw [← slot]
  exact pending_both f.valid (by omega) inner (pair inner)

theorem Forest.after_scan (f : Forest l a s) (lo : 2 ≤ i) (hi : i < count l)
    (free : a.len i < capacity l i) (tab : HT3.Matched.Table s (a.len i) m)
    (base : TopHash.start s = lists l i) (slot : TopHash.slot s = record l i (a.len i))
    (low : (s.getReg .x4).toNat < 0xc0000)
    (pair : i < count l / 2 → Both l a i (s.getReg .x17,s.getReg .x18))
    (out : OwnerMatched.Scanned (seekPC l) (matched l) (resumed l (pending l s)) u (a.len i)) :
    Forest l (a.bump i) u := by
  have init := f.store lo hi free tab.space slot pair
  have cur : (resumed l (pending l s)).getReg .x16 = lists l i :=
    (OwnerMatched.Meter.node l tab.space).1.trans base
  have dst : (resumed l (pending l s)).getReg .x8 = record l i (a.len i) := slot
  have keep := scan_links init.valid hi free (s := resumed l (pending l s)) low cur dst out
  refine init.move ?_ init.valid rfl
  intro j small high x hx
  exact keep j small high x hx

#print axioms Forest.hash
#print axioms Forest.store
#print axioms Forest.after_scan
end Alias29.U2752.LogHeap.Meter
