import SignLogCapChildFrameScan2752
import SignLogCapChildFramesDeep2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)

open Lazy (ScanData ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

structure HeapKeep (h : Height) (c : Nat → Nat) (s t : MachineState) : Prop where
  bank : ∀ z : Word, 0x104000 ≤ z.toNat → z.toNat < (childLayout h).base 4 → t.getMem z = s.getMem z
  records : ∀ p, (childLayout h).used c p → ∀ off : Word, off.toNat < 32 →
    t.getMem (p+off) = s.getMem (p+off)

variable {u : MachineState} {p : Word} {c' : Nat → Nat}

theorem HeapKeep.trans (a : HeapKeep h c s t) (b : HeapKeep h c' t u)
    (inc : ∀ k, c k ≤ c' k) : HeapKeep h c s u := by
  refine ⟨fun z lo hi => (b.bank z lo hi).trans (a.bank z lo hi),?_⟩
  intro p hp off lt
  refine (b.records p ?_ off lt).trans (a.records p hp off lt)
  obtain ⟨k,r,lo,live,room,pos⟩ := hp
  exact ⟨k,r,lo,live.trans_le (inc k),room,pos⟩

theorem HeapKeep.cursor (hi : j < 128) (mem : ∀ z, z ≠ framePtr j+24 → t.getMem z = s.getMem z) :
    HeapKeep h c s t := by
  have keep (z : Word) (lo : 0x104000 ≤ z.toNat) : t.getMem z = s.getMem z := by
    apply mem
    intro eq
    have ptr := Lazy.frame_nat hi
    have off : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at lo
    omega
  refine ⟨fun z lo _ => keep z lo,?_⟩
  intro x hx off lt
  have valid := ((childLayout h).used_pool c).entry x hx
  have bound := valid.2.1
  apply keep
  rw [BitVec.toNat_add_of_lt (by omega)]
  exact le_trans valid.1 (Nat.le_add_right _ _)

theorem HeapKeep.append (lo : 4 ≤ j) (hi : j < 128)
    (ptr : s.getReg .x4 = framePtr j) (room : c j < (childLayout h).cap j)
    (pos : p.toNat = (childLayout h).slot j (c j)) (write : ExtensionMemory s t p) :
    HeapKeep h c s t := by
  have bound : (s.getReg .x4).toNat < 0x104000 := by rw [ptr,Lazy.frame_nat hi]; omega
  refine ⟨?_,fun x hx => write.old bound (((childLayout h).used_pool c).entry x hx)
    ((childLayout h).margins (by omega) room pos x hx)⟩
  intro z low high
  have base : (childLayout h).base 4 ≤ (childLayout h).base j := by
    rcases lo.eq_or_lt with e|lt
    · rw [e]
    · have := (childLayout h).ordered (by decide : 2 ≤ 4) lt
      omega
  unfold Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.slot at pos
  exact write z (by omega) (by intro eq; rw [eq] at low; omega) (.inl (by omega))

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
