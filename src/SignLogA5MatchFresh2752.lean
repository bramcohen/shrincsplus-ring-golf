import SignLogA5BucketReads2752
import SignOwnerHeapAppend
import SignLogHeapRuleMatch2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Cache (Slot)
open WordMem
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (endAt limitAt Drawn)
open Signer.OwnerTip (w)
open Stores.Owner.Lazy (Hit record source peer)
open Deep (linked)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n k r : ℕ}

theorem matchReady (hit : Hit h (Deep.linked h s) u j n k r) (row : Stores.Owner.Lazy.Row s j n k)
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
  rw [hit.lo,hit.hi,Stores.Owner.Lazy.left,Stores.Owner.Lazy.right,Stores.Owner.Lazy.drawn,Stores.Owner.Lazy.partner,src,dst]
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
    exact Stores.Owner.Lazy.frame_ne (j := j/2) (by omega) (by omega) eq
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
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (endAt limitAt)
open Signer.OwnerTip (w small)
open Alias29.U2752.LogHeap.Logical (Stored TwinSpec)
open HT3.Matched (old equal)
open Stores.Owner.Heap (slot_eq)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

theorem Layout.oldAddr (l : Layout h A c s) (ptr : s.getReg .x4 = framePtr j)
    (lo : 1 ≤ j) (hi : j < 2*h.count) (le : i ≤ c j) : old s i = w (A j+32*i) := by
  rw [old,TopHash.start,ptr]
  exact l.address lo hi le

theorem Layout.free (l : Layout h A c s) (ptr : s.getReg .x4 = framePtr j)
    (lo : 1 ≤ j) (hi : j < 2*h.count) (room : endAt s j < limitAt s j) :
    TopHash.slot s = w (A j+32*c j) ∧ (A j+32*c j)%8 = 0 ∧
    0x104000 ≤ A j+32*c j ∧ A j+32*c j+32 ≤ 0x800000 := by
  have f := l.inv.cells j lo hi
  have := f.low
  have := f.align
  have := f.count
  have := f.high
  have := f.room room
  rw [← l.start j lo hi]
  refine ⟨BitVec.eq_of_toNat_eq ?_,by omega,by omega,by omega⟩
  rw [slot_eq ptr,small (by omega)]
  omega

theorem Book.equalOld (book : Book A c L s t) (left : s.getReg .x4 = framePtr j)
    (right : t.getReg .x4 = framePtr j) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (lt : i < c j) : equal t a i ↔ equal s a i := by
  have live : PathWire.Occupied h c s (Stores.Owner.Lazy.record s j i) := ⟨j,i,lo,hi,lt,rfl⟩
  have same := book.frames.live.label _ live
  rw [book.left.address lo hi lt.le,PathWire.words,PathWire.words] at same
  rw [equal,equal,book.left.oldAddr left lo hi lt.le,book.right.oldAddr right lo hi lt.le]
  have eq := Prod.mk.inj same
  rw [eq.1,eq.2]

theorem twinUnique (l : TwinSpec s a n p) (r : TwinSpec t a n q)
    (eq : ∀ i < n, equal t a i ↔ equal s a i) : p = q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some i =>
      obtain ⟨hi,_,yes⟩ := r
      exact False.elim (l i hi ((eq i hi).mp yes))
  | some i =>
    obtain ⟨hi,prior,yes⟩ := l
    cases q with
    | none => exact False.elim (r i hi ((eq i hi).mpr yes))
    | some k =>
      obtain ⟨hk,before,hit⟩ := r
      rcases lt_trichotomy i k with lt|same|gt
      · exact False.elim (before i lt ((eq i hi).mpr yes))
      · rw [same]
      · exact False.elim (prior k gt ((eq k hk).mp hit))

theorem Book.twins (book : Book A c L s t) (left : s.getReg .x4 = framePtr j)
    (right : t.getReg .x4 = framePtr j) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (l : TwinSpec s a (c j) p) (r : TwinSpec t a (c j) q) :
    p = q :=
  twinUnique l r (fun _ lt => book.equalOld left right lo hi lt)

theorem veto (l : Stored s u a n m p) (r : Stored t v a n m p)
    (same : t.getReg .x26 = s.getReg .x26) : v.getReg .x26 = u.getReg .x26 := by
  rw [l.veto,r.veto,same]

theorem storedFit (l : Stored s u a n m p) : Fit u (TopHash.slot s) := by
  rw [Fit,l.record.lo,l.record.hi]
  exact (Stores.Cached.value_parent a).trans_lt (Stores.Cached.parent_lt a)
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (bump)
open Signer.OwnerTip (w read small)
open Alias29.U2752.LogHeap.Logical (Stored)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

variable {b : ℕ}

theorem halves (s : MachineState) (al : b%8 = 0) (hi : b+32 ≤ 0x800000)
    (k : ℕ) (hk : k = 16 ∨ k = 24) :
    s.getWord32 (w (b+k)) = extractWord32 (s.getMem (w b+w k)) 0 ∧
    s.getWord32 (w (b+(k+4))) = extractWord32 (s.getMem (w b+w k)) 1 := by
  have add : w b+w k = w (b+k) := by unfold w; rw [BitVec.ofNat_add]
  have one : alignToDword (w (b+k)) = w (b+k) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,small (by omega)]
    omega
  have two : alignToDword (w (b+(k+4))) = w (b+k) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,small (by omega),small (by omega)]
    omega
  rw [getWord32_eq,getWord32_eq,one,two,add,byteOffset_eq,byteOffset_eq,
    small (by omega),small (by omega),show (b+k)%8/4 = 0 by omega,
    show (b+(k+4))%8/4 = 1 by omega]
  exact ⟨rfl,rfl⟩

theorem readFields {flag : BitVec 32} (l : HT3.Matched.Record s u a m)
    (last : extractWord32 (u.getMem (TopHash.slot s+24)) 1 = flag) (pos : TopHash.slot s = w b)
    (al : b%8 = 0) (hi : b+32 ≤ 0x800000) :
    u.getWord32 (w (b+16)) = (s.getReg .x17).truncate 32 ∧
    u.getWord32 (w (b+20)) = (s.getReg .x18).truncate 32 ∧
    read u (b+24) = a.toNat % 2^120 % m ∧
    u.getWord32 (w (b+28)) = flag := by
  obtain ⟨x,y⟩ := halves u al hi 16 (.inl rfl)
  obtain ⟨z,q⟩ := halves u al hi 24 (.inr rfl)
  rw [← pos] at x y z q
  exact ⟨x.trans l.left,y.trans l.right,
    (congrArg BitVec.toNat z).trans l.label,q.trans last⟩

theorem pairedFields {flag : BitVec 32} (l : HT3.Matched.Record s u a m) (r : HT3.Matched.Record t v a m)
    (one : extractWord32 (u.getMem (TopHash.slot s+24)) 1 = flag)
    (two : extractWord32 (v.getMem (TopHash.slot t+24)) 1 = flag)
    (pos : TopHash.slot s = w b) (pos' : TopHash.slot t = w b)
    (al : b%8 = 0) (hi : b+32 ≤ 0x800000)
    (op : Operands A c j s t) (inner : j < h.count) :
    Cell A (bump c j 1) L u v j b := by
  obtain ⟨x,y,z,flag⟩ := readFields l one pos al hi
  obtain ⟨x',y',z',flag'⟩ := readFields r two pos' al hi
  have add : w b + 8 = w (b+8) := by
    change w b+w 8 = _
    unfold w
    rw [BitVec.ofNat_add]
  have more (k : ℕ) : c k ≤ bump c j 1 k := by unfold bump; split <;> omega
  refine ⟨?_,?_,z'.trans z.symm,congrArg BitVec.toNat (flag'.trans flag.symm),?_⟩
  · have one := l.lo
    have two := r.lo
    rw [pos] at one
    rw [pos'] at two
    exact two.trans one.symm
  · rw [← add]
    have one := l.hi
    have two := r.hi
    rw [pos] at one
    rw [pos'] at two
    exact two.trans one.symm
  · intro e he
    rw [Target,if_pos inner]
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
    · obtain ⟨i,lt,eq⟩ := op.left
      rw [op.first] at x'
      exact ⟨s.getReg .x17,⟨i,lt.trans_le (more _),eq⟩,x,x'⟩
    · obtain ⟨i,lt,eq⟩ := op.right
      rw [op.second] at y'
      rw [show b+4*1+16 = b+20 by omega]
      exact ⟨s.getReg .x18,⟨i,lt.trans_le (more _),eq⟩,y,y'⟩

theorem freshMatch (l : Stored s u a n m p) (r : Stored t v a n m p)
    (pos : TopHash.slot s = w b) (pos' : TopHash.slot t = w b)
    (al : b%8 = 0) (hi : b+32 ≤ 0x800000)
    (op : Operands A c j s t) (inner : j < h.count) :
    Cell A (bump c j 1) L u v j b := by
  exact pairedFields l.record r.record l.newFlag r.newFlag pos pos' al hi op inner
end

#print axioms freshMatch
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
