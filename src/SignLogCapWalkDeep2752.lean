import SignLogCapWalkPairRun2752
import SignLogCapWalkPool2752
import SignLogCapChildDeep2752

/-! An internal save keeps both link chains, regardless of the twin
scan outcome. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Entry Tree)
open SignerLog.Scan.PathWindow.OwnerPair (paidDeep)
open LogHeads.Bucket.Site (ControlMemory ChildReady)
open LogHeads.Bucket.Site.ChildInsert (Layout Frozen CacheOK deepOccupied deepRegions
  pairOutput joinReturn deepSame)
open LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open OwnerMatched (request)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1900000

variable {H i m d : Nat} {L : Layout H} {c depth : Nat → Nat} {l : Tree}
    {entry s : MachineState} {q : Hash}

theorem Slots.deep (a : Slots (AtDepth L c depth) s) (lo : 2 ≤ i)
    (room : c i < L.cap i) (level : depth i = d+1)
    (pc : s.pc = TopSeek.loc l.seek 90) (pair : TopHash.PairReady s)
    (table : HT3.Matched.Table s (c i) m) (deep : TopHash.parent s ≠ s.getReg .x6)
    (low : 0x101000 ≤ (s.getReg .x4).toNat) (high : (s.getReg .x4).toNat < 0x104000)
    (mode : s.getReg .x7 = 0) (ready : ChildReady s)
    (cache : CacheOK q entry s) (fr : Frozen entry s)
    (start : (TopHash.start s).toNat = L.base i) (pos : (TopHash.slot s).toNat = L.slot i (c i))
    (left : AtDepth L c depth d (s.getReg .x17))
    (right : AtDepth L c depth d (s.getReg .x18)) :
    ∃ t tw, Leg q s t 1 (7*c i+72) ∧
      LogHeap.Logical.Stored s t (q (request s)) (c i) m tw ∧
      LogHeap.Logical.TwinSpec s (q (request s)) (c i) tw ∧
      t.pc = TopSeek.loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x3 = s.getReg .x3 ∧
      CacheOK q entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      Slots (AtDepth L (bump c i) depth) t := by
  obtain ⟨t,tw,run,st,spec,u,out,agree⟩ := paidDeep q pc pair table deep (by omega)
  have valid : Entry (TopHash.slot s) := L.pool.entry _ ⟨i,c i,lo,room,pos⟩
  obtain ⟨ft,ctrl,silent⟩ := deepRegions out agree table low valid fr
  have keep := deepOccupied out agree ((ft 4376 (.inl (by decide))).trans (fr 4376 (.inl (by decide))).symm) silent high (L.used_pool c)
    (fun _ h => L.old_used lo room start h) (L.margins lo room pos)
  obtain ⟨next,rt,x4,x7,x6,x3⟩ := joinReturn out agree ready mode
    (fun z hz => deepSame out agree table low valid z (by omega))
  refine ⟨t,tw,run,st,spec,next,rt,x4,x7,x6,x3,silent.cache cache,ft,ctrl,
    a.bumpAt silent.keep lo room pos keep.pair keep.height ?_⟩
  have lv := (a.valid _ _ left).2.1
  have rv := (a.valid _ _ right).2.1
  obtain ⟨_,links,_⟩ := pairOutput out agree (by omega) (by omega)
  rw [level,ChildrenAt,links]
  exact ⟨left.extend i,right.extend i⟩

#print axioms Slots.deep
end Alias29.U2752.LogCap.OwnerWalk
