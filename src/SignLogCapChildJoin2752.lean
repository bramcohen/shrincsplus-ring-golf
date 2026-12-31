import SignLogCapChildPayload2752
import SignLogCapNextDemand2752
import SignLogCapTreeFrame2752
import SignLogCapCarried2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open ShrincsGolfCandidate.Match (disc newp)
open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Signer.Scan.Lower (children)
open Signer.Scan.Stores.OwnerOffer (Entry)
set_option autoImplicit false

def joinHeader (H d i : Nat) : Word :=
  BitVec.ofNat 64 (6*2^8 + (H-1-d)*2^28 + (i-2^d)*2^16)

def joinWords (hdr pos : Word) (v : RowLabel × RowLabel) : Nat → Word
  | 0 => hdr
  | 1 => pos
  | 2 => BitVec.ofNat 64 v.1.val
  | 3 => BitVec.ofNat 64 (v.1.val / 2^64)
  | 4 => BitVec.ofNat 64 v.2.val
  | 5 => BitVec.ofNat 64 (v.2.val / 2^64)
  | _ => 0

def joinValue (h : Hash) (hdr pos : Word) (v : RowLabel × RowLabel) :=
  decoded (h (mkQuery 1 (by decide) (joinWords hdr pos v)))

theorem nextJoin {xs ys zs : List RowLabel} {m cap : Nat} {h : Hash} {hdr pos : Word}
    {agree : RowLabel → RowLabel → Bool}
    (eq : zs = ((disc agree xs ys (stopStep xs ys)).take cap).map (joinValue h hdr pos))
    (live : m < zs.length) :
    ∃ q v, emitHalfStep agree xs ys (m+1) = q+1 ∧
      (disc agree xs ys q).length ≤ m ∧
      (newp agree xs ys q)[m - (disc agree xs ys q).length]? = some v ∧
      zs[m] = joinValue h hdr pos v := by
  have room := live
  rw [eq,List.length_map,List.length_take] at room
  obtain ⟨q,step,before,idx,sel⟩ :=
    Uniform2752.GiveUp.LogRows.Orders.NextDemand.select agree xs ys (joinValue h hdr pos) room
  rw [← eq,List.getElem?_eq_getElem live,List.getElem?_eq_getElem idx] at sel
  exact ⟨q,_,step,before,List.getElem?_eq_getElem idx,Option.some.inj sel⟩

theorem joined {P : Word → Prop} {s : MachineState} {j : Nat} {x : Word} {a : BitVec 256}
    (entry : Entry x) (slot : P x) (data : Record s x (decoded a))
    (left : EntryTree s j (children s x).1 ∧ Allocated P s j (children s x).1)
    (right : EntryTree s j (children s x).2 ∧ Allocated P s j (children s x).2) :
    EntryTree s (j+1) x ∧ Allocated P s (j+1) x :=
  ⟨.join entry (bounded_payload data (payload_bound a)) left.1 right.1,
    by rw [Allocated]; exact ⟨slot,left.2,right.2⟩⟩

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
