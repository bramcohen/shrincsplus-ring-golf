import SignLogCapChildDeep2752
import SignLogCapChildWrites2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Matched (Table old)
open Signer.Scan.Stores.OwnerOffer (Entry Tree)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.PathWindow.OwnerPair (nonroot_stored)
open OwnerMatched (request)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t entry : MachineState} {n m i : Nat} {l : Tree} {P Q : Word → Prop} {h : Hash}

theorem deepExtension {xs : List RowLabel}
    (pc : s.pc = TopSeek.loc l.seek 90) (pair : TopHash.PairReady s) (table : Table s n m)
    (deep : TopHash.parent s ≠ s.getReg .x6) (lo : 0x101000 ≤ (s.getReg .x4).toNat)
    (hi : (s.getReg .x4).toNat < 0x104000) (mode : s.getReg .x7 = 0)
    (ready : ChildReady s) (clear : s.getReg .x26 = 0)
    (cache : CacheOK h entry s) (fr : Frozen entry s) (choices : Signer.OwnerMenu.Choices entry)
    (pool : Pool P) (oldSlots : ∀ k < n, P (old s k))
    (apart : ∀ x, P x → x.toNat+32 ≤ (TopHash.slot s).toNat ∨
      (TopHash.slot s).toNat+32 ≤ x.toNat)
    (valid : Entry (TopHash.slot s)) (slot : Q (TopHash.slot s)) (inc : ∀ z, P z → Q z)
    (left : Held P s i (s.getReg .x17)) (right : Held P s i (s.getReg .x18))
    (ok : xs.Nodup) (live : n < xs.length)
    (older : ∀ k (hk : k < n), Record s (old s k) (xs[k]'(lt_trans hk live)))
    (current : decoded (h (request s)) = xs[n]) :
    ∃ t k, k ≤ 7*n+55 ∧ Prefix SignerLog.image h ownerStop s t k ∧
      t.pc = TopSeek.loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x26 = 0 ∧ CacheOK h entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      OccupiedFrame P s t ∧ Held Q t (i+1) (TopHash.slot s) ∧ Record t (TopHash.slot s) xs[n] ∧
      TopHash.start t = TopHash.start s ∧ (TopHash.slot t).toNat = (TopHash.slot s).toNat+32 ∧
      extractWord32 (t.getMem (TopHash.slot s+24)) 1 = 0 ∧
      (extractWord32 (t.getMem (TopHash.slot s+24)) 0).toNat = (h (request s)).toNat % 2^120 % m ∧
      ExtensionMemory s t (TopHash.slot s) := by
  obtain ⟨t,k,tw,run,_,cost,stored,_,v,out,agree⟩ := nonroot_stored h pc pair table deep (by omega)
  obtain ⟨ft,ctrl,silent⟩ := deepRegions out agree table lo valid fr
  have ct := silent.cache cache
  have keep := deepOccupied out agree ((ft 4376 (.inl (by decide))).trans (fr 4376 (.inl (by decide))).symm) silent hi pool oldSlots apart
  have move {x : Word} (held : Held P s i x) : Held Q t i x :=
    Held.widen (P := P) (keep.move held.1 held.2.1 held.2.2 ct ft (choices.move ft)) inc
  obtain ⟨next,rt,x4,x7,x6,x3⟩ := joinReturn out agree ready mode
    (fun z hz => deepSame out agree table lo valid z (by omega))
  obtain ⟨zero,cell⟩ := pairClear out agree (noPairTwin ok live older current) clear
  have lv := left.1.basic.1.2.1
  have rv := right.1.basic.1.2.1
  obtain ⟨data,_,tag⟩ := pairOutput out agree (by omega) (by omega)
  rw [current] at data
  refine ⟨t,k,cost,run,next,rt,x4,x7,x6,x3,zero,ct,ft,ctrl,keep,
    heldJoin out agree valid slot (move left) (move right),data,?_,?_,cell,tag,deepWrites stored zero⟩
  · exact stored.startEq
  · exact stored.endEq

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
