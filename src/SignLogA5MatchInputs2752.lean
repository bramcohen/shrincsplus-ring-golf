import SignLogA5BucketReads2752
import SignOwnerHeapAppend

/-! See SignLogA5MatchInputs2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy (Hit record source peer)
open Deep (linked)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n k r : ℕ}

theorem matchReady (hit : Hit h (Deep.linked h s) u j n k r) (row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k)
    (lo : 1 < j) (ports : TopHash.Ports s) : TopHash.PairReady u :=
  hit.ready (Deep.rowLink h row) lo
    ⟨ports.mode,ports.src,ports.bytes,ports.dst,ports.radix⟩

def operand (A : ℕ → ℕ) (j n i e : ℕ) :=
  w (A (2*j+e) + 32*(if n%2 = e then n/2 else i))

theorem Layout.operands (a : Layout h A c u) (hit : Hit h (Deep.linked h s) u j n k r)
    (lo : 1 < j) (hi : j < h.count) (d : Drawn c j n) :
    u.getReg .x17 = operand A j n (k+r) 0 ∧ u.getReg .x18 = operand A j n (k+r) 1 ∧
    At A c (2*j) (u.getReg .x17) ∧ At A c (2*j+1) (u.getReg .x18) := by
  have := Stores.Owner.Heap.width h
  have recEq (m i : ℕ) (low : 1 ≤ m) (high : m < 2*h.count) (lt : i < c m) :
      record (Deep.linked h s) m i = w (A m+32*i) := by
    rw [← a.address low high lt.le,record,record,hit.first (by omega) (show m < 128 by omega)]
  have ds : n/2 < c (source j n) := by rw [d.fromCount]; omega
  have dp : k+r < c (peer j n) := by rw [d.otherCount]; exact hit.bound
  have src := recEq (source j n) (n/2) (by unfold source; omega) (by unfold source; omega) ds
  have dst := recEq (peer j n) (k+r) (by unfold peer; omega) (by unfold peer; omega) dp
  rw [hit.lo,hit.hi,Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.left,Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.right,Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.drawn,Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner,src,dst]
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with e|e
  · simp only [operand,source,peer,e,if_true,Nat.add_zero,Nat.sub_zero,
      show (0:ℕ) ≠ 1 by decide,if_false] at ds dp ⊢
    exact ⟨rfl,rfl,⟨_,ds,rfl⟩,⟨_,dp,rfl⟩⟩
  · simp only [operand,source,peer,e,if_true,Nat.add_zero,Nat.sub_self,
      show (1:ℕ) ≠ 0 by decide,if_false] at ds dp ⊢
    exact ⟨rfl,rfl,⟨_,dp,rfl⟩,⟨_,ds,rfl⟩⟩

structure Operands (A c : ℕ → ℕ) (j : ℕ) (u v : MachineState) : Prop where
  left : At A c (2*j) (u.getReg .x17)
  right : At A c (2*j+1) (u.getReg .x18)
  first : v.getReg .x17 = u.getReg .x17
  second : v.getReg .x18 = u.getReg .x18

theorem Book.operands (a : Book A c L u v)
    (l : Hit h (Deep.linked h s) u j n k r) (b : Hit h (Deep.linked h t) v j n k r)
    (lo : 1 < j) (hi : j < h.count) (d : Drawn c j n) : Operands A c j u v := by
  obtain ⟨x,y,p,q⟩ := a.left.operands l lo hi d
  obtain ⟨x',y',_,_⟩ := a.right.operands b lo hi d
  exact ⟨p,q,x'.trans x.symm,y'.trans y.symm⟩

theorem Operands.request (op : Operands A c j u v) (a : Book A c L u v)
    (lo : 1 < j) (hi : j < h.count) (left : u.getReg .x4 = framePtr j)
    (right : v.getReg .x4 = framePtr j)
    (header : v.getMem (framePtr j+32) = u.getMem (framePtr j+32))
    (tree : v.getMem 0x2008 = u.getMem 0x2008) :
    OwnerMatched.request v = OwnerMatched.request u := by
  have p := a.frames.live.label _ (op.left.occupied a.left (by omega) (by omega))
  have q := a.frames.live.label _ (op.right.occupied a.left (by omega) (by omega))
  unfold PathWire.words at p q
  unfold OwnerMatched.request
  apply congrArg TopHash.packet
  funext i
  match i with
  | 0 =>
    change TopHash.header v = TopHash.header u
    rw [TopHash.header,TopHash.header,left,right,header]
  | 1 => exact tree
  | 2 => rw [TopHash.pairWords,TopHash.pairWords,op.first]; exact congrArg Prod.fst p
  | 3 => rw [TopHash.pairWords,TopHash.pairWords,op.first]; exact congrArg Prod.snd p
  | 4 => rw [TopHash.pairWords,TopHash.pairWords,op.second]; exact congrArg Prod.fst q
  | 5 => rw [TopHash.pairWords,TopHash.pairWords,op.second]; exact congrArg Prod.snd q
  | _i+6 => rfl

theorem Layout.parent (a : Layout h A c u) (lo : 1 < j) (hi : j < h.count)
    (ptr : u.getReg .x4 = framePtr j) : TopHash.parent u = framePtr (j/2) := by
  rw [TopHash.parent,ptr]
  exact (a.inv.cells j (by omega) (by omega)).parent

theorem Layout.branch (a : Layout h A c u) (lo : 1 < j) (hi : j < h.count)
    (ptr : u.getReg .x4 = framePtr j) (root : u.getReg .x6 = 0x101040) :
    TopHash.parent u = u.getReg .x6 ↔ j < 4 := by
  rw [a.parent lo hi ptr,root]
  have := Stores.Owner.Heap.width h
  constructor
  · intro eq
    by_contra bad
    exact Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_ne (j := j/2) (by omega) (by omega) eq
  · intro low
    rw [show j/2 = 1 by omega]
    rfl

theorem Book.tables (a : Book A c L u v) (lo : 1 < j) (hi : j < h.count)
    (left : u.getReg .x4 = framePtr j) (right : v.getReg .x4 = framePtr j)
    (room : endAt u j < limitAt u j) (limit : limitAt v j = limitAt u j)
    (desc : TopSeek.word v (framePtr (j/2)) 12 = TopSeek.word u (framePtr (j/2)) 12) :
    ∃ m, HT3.Matched.Table u (c j) m ∧ HT3.Matched.Table v (c j) m := by
  have other : endAt v j < limitAt v j := by
    rw [limit,a.frames.finish (by omega : 1 ≤ j) (by omega)]
    exact room
  obtain ⟨m,p⟩ := a.left.inv.table lo hi left room
  obtain ⟨_,q⟩ := a.right.inv.table lo hi right other
  have same : TopHash.modulus v = TopHash.modulus u := by
    rw [TopHash.modulus,TopHash.modulus,a.left.parent lo hi left,a.right.parent lo hi right]
    exact desc
  exact ⟨m,p,q.space,q.before,q.aligned,q.count,p.fit,same.trans p.modEq⟩

#print axioms matchReady
#print axioms Layout.operands
#print axioms Book.operands
#print axioms Operands.request
#print axioms Layout.parent
#print axioms Layout.branch
#print axioms Book.tables
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
