import SignLogCapWalkInsert2752
import SignLogCapWalkPool2752
import SignLogCapChildCutFrame2752

/-! Occupancy at the indexed call, before publishing the link.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Entry Tree)
open SignerLog.Scan.PathWindow.OwnerPair (paidInsert oldNext)
open LogHeads.Bucket.Site (ChildReady)
open LogHeads.Bucket.Site.ChildInsert (Layout Frozen CacheOK PairMemory pairMemory
  pairLinks cutReady cutReg cutTag)
open LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open OwnerMatched (request)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {H i d : Nat} {L : Layout H} {c depth : Nat → Nat} {l : Tree}
    {entry s : MachineState} {q : Hash}

theorem Slots.insert (a : Slots (AtDepth L c depth) s) (lo : 2 ≤ i)
    (room : c i < L.cap i) (level : depth i = d+1)
    (pc : s.pc = TopSeek.loc l.seek 90) (pair : TopHash.PairReady s)
    (table : HT3.Matched.Table s (c i) 128) (ready : ChildReady s)
    (cache : CacheOK q entry s) (fr : Frozen entry s)
    (pos : (TopHash.slot s).toNat = L.slot i (c i))
    (left : AtDepth L c depth d (s.getReg .x17))
    (right : AtDepth L c depth d (s.getReg .x18)) :
    ∃ t, Leg q s t 1 59 ∧ t.pc = l.seek+528 ∧
      HT3.Matched.Fresh s (oldNext l t) (q (request s)) (c i) 128 ∧
      t.getReg .x16 = TopHash.residue (TopHash.modulus s)
        ((q (request s)).extractLsb' 0 64) (TopHash.mid (q (request s))) ∧
      ChildReady t ∧ CacheOK q entry t ∧ Frozen entry t ∧ PairMemory s t ∧
      t.getReg .x8 = TopHash.slot s ∧ LogHeads.Append.pointer t (t.getReg .x8+28) = 0 ∧
      Slots (AtDepth L (bump c i) depth) t := by
  obtain ⟨t,run,ins,key,fresh,receipt⟩ := paidInsert q pc pair table
  have valid : Entry (TopHash.slot s) := L.pool.entry _ ⟨i,c i,lo,room,pos⟩
  have same : PairMemory s t := pairMemory fresh rfl valid
  have keep := same.occupied (P := L.used c)
    (fun x hx => ⟨(L.used_pool c).entry x hx,L.margins lo room pos x hx⟩)
  have address := (cutReg fresh).1
  have tail := (cutTag fresh valid).2
  refine ⟨t,run,ins,fresh,key,cutReady fresh receipt same ready,same.silent.cache cache,
    same.frozen fr,same,address,by rw [address]; exact tail,
    a.bumpAt keep.keep lo room pos keep.pair keep.height ?_⟩
  have lv := (a.valid _ _ left).2.1
  have rv := (a.valid _ _ right).2.1
  have links := pairLinks (t := t) fresh rfl (by omega) (by omega)
  rw [level,ChildrenAt,links]
  exact ⟨left.extend i,right.extend i⟩

#print axioms Slots.insert
end Alias29.U2752.LogCap.OwnerWalk
