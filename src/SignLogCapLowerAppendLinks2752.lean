import SignLogCapLowerForest2752
import SignLogCapLowerBump2752
import SignLogCapLowerSpatial2752
import SignLogCapLowerFields2752
import SignLogCapLowerLayout2752
import SignLogCapLowerTable2752
import SignLogCapLowerTag2752

namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

section
open Signer.Scan
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
variable {l : Layer} {s t : MachineState} {a b : Account}
    {i j : Nat} {x : Word} {q : Word × Word}

def KeepsLinks (l : Layer) (a : Account) (s t : MachineState) :=
  ∀ j, 2 ≤ j → j < count l / 2 → ∀ x, Occupied l a j x →
    t.getMem (x+16) = s.getMem (x+16)

theorem Forest.empty (l : Layer) (s : MachineState) : Forest l Account.empty s := by
  refine ⟨(Account.zero l).1,?_⟩
  rintro j lo hi x ⟨n,hn,_⟩
  exact (Nat.not_lt_zero n hn).elim

theorem Forest.move (f : Forest l a s) (k : KeepsLinks l a s t)
    (valid : Account.Valid l b) (same : b.len = a.len) : Forest l b t := by
  refine ⟨valid,?_⟩
  intro j lo hi x hx
  have old : Occupied l a j x := by unfold Occupied at hx ⊢; rw [same] at hx; exact hx
  have link := f.links j lo hi x old
  unfold Both Occupied Lower.children at link ⊢
  rw [k j lo hi x old,same]
  exact link

theorem Occupied.bump (h : Occupied l a j x) (i : Nat) :
    Occupied l (a.bump i) j x := by
  unfold Occupied
  simp only [Account.bump]
  split
  · exact grow h
  · exact h

theorem Both.bump (h : Both l a j q) (i : Nat) :
    Both l (a.bump i) j q := ⟨Occupied.bump h.1 i,Occupied.bump h.2 i⟩

theorem Forest.extend (f : Forest l a s) (k : KeepsLinks l a s t)
    (free : a.len i < capacity l i)
    (new : i < count l / 2 → Both l a i (Lower.children t (record l i (a.len i)))) :
    Forest l (a.bump i) t := by
  refine ⟨f.valid.bump_one free,?_⟩
  intro j lo hi x hx
  have prior (old : Occupied l a j x) : Both l (a.bump i) j (Lower.children t x) := by
    have eq : Lower.children t x = Lower.children s x := by
      unfold Lower.children; rw [k j lo hi x old]
    rw [eq]
    exact (f.links j lo hi x old).bump i
  by_cases e : j = i
  · subst j
    obtain ⟨n,hn,rfl⟩ := hx
    have lim : n < a.len i + 1 := by simpa [Account.bump] using hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lim) with old|rfl
    · exact prior ⟨n,old,rfl⟩
    · exact (new hi).bump i
  · apply prior
    simpa [Occupied,Account.bump,e] using hx
end

section
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
variable {l : Layer} {i j r k : Nat} {x y : Word}

theorem Room.earlier (lt : i < j) (hi : j < count l) (a : Room l i x) (b : Room l j y) :
    x.toNat + 32 ≤ y.toNat := by
  have edge := monotone (show i+1 ≤ j from lt) hi.le
  rw [list_step (lt.trans hi)] at edge
  have := a.hi
  have := b.lo
  omega

theorem record_gap (hi : i < count l) (hj : j < count l)
    (u : r < capacity l i) (v : k < capacity l j) (ne : i ≠ j ∨ r ≠ k) :
    (record l i r).toNat + 32 ≤ (record l j k).toNat ∨
    (record l j k).toNat + 32 ≤ (record l i r).toNat := by
  have a := room_live hi u (latest l i r)
  have b := room_live hj v (latest l j k)
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact .inl (a.earlier lt hj b)
  · rw [record_num hi u.le,record_num hi v.le]
    omega
  · exact .inr (b.earlier gt hi a)

theorem Room.middle (a : Room l i x) (hi : i < count l) :
    (x+16).toNat = x.toNat + 16 := by
  have := a.bounds hi
  exact BitVec.toNat_add_of_lt (by change x.toNat + 16 < 2^64; omega)

theorem middle_ne_tag (hi : i < count l) (hj : j < count l)
    (u : r < capacity l i) (v : k < capacity l j) :
    record l i r + 16 ≠ record l j k + 24 := by
  by_cases same : i = j ∧ r = k
  · obtain ⟨rfl,rfl⟩ := same
    rw [Ne,BitVec.add_right_inj]
    decide
  have a := room_live hi u (latest l i r)
  have b := room_live hj v (latest l j k)
  have bound := b.bounds hj
  have gap := record_gap hi hj u v (by tauto)
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [a.middle hi,BitVec.toNat_add_of_lt (by
    change (record l j k).toNat + 24 < 2^64; omega)] at h
  change (record l i r).toNat + 16 = (record l j k).toNat + 24 at h
  omega
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open OwnerMatched.Meter (pending fields)
open WordMem
variable {l : Layer} {s t : MachineState} {a : Account} {i j n : ℕ} {x : Word}

theorem Occupied.fits (h : Occupied l a j x) (valid : Account.Valid l a)
    (lo : 2 ≤ j) (hi : j < count l) : (x.truncate 32).zeroExtend 64 = x :=
  ((room_live hi (valid.length j lo hi) h).fits hi).1

theorem pending_keeps (valid : Account.Valid l a) (hi : i < count l)
    (lt : a.len i < capacity l i) (pos : TopHash.slot s = record l i (a.len i))
    (space : TopHash.Space s) : KeepsLinks l a s (pending l s) := by
  rintro j lo h x ⟨k,hk,rfl⟩
  have bound : j < count l := by omega
  have old := hk.trans_le (valid.length j lo bound)
  have gap := record_gap bound hi old lt (by
    by_cases eq : j = i
    · subst j; exact .inr hk.ne
    exact .inl eq)
  apply OwnerMatched.Meter.away l space
  rw [pos,(room_live bound old (latest l j k)).middle bound]
  omega

theorem pending_children (l : Layer) (s : MachineState)
    (left : ((s.getReg .x17).truncate 32).zeroExtend 64 = s.getReg .x17)
    (right : ((s.getReg .x18).truncate 32).zeroExtend 64 = s.getReg .x18) :
    Lower.children (pending l s) (TopHash.slot s) = (s.getReg .x17,s.getReg .x18) := by
  have ne : TopHash.slot s + 16 ≠ TopHash.slot s + 24 := by
    rw [Ne,BitVec.add_right_inj]; decide
  unfold Lower.children
  rw [fields,if_neg ne,if_pos rfl]
  simp only [(extractWord32_replaceWord32_other _ _).2,
    (extractWord32_replaceWord32_same _ _).1,(extractWord32_replaceWord32_same _ _).2,
    left,right]

theorem pending_both (valid : Account.Valid l a) (lo : 1 ≤ i) (hi : i < count l / 2)
    (both : Both l a i (s.getReg .x17,s.getReg .x18)) :
    Both l a i (Lower.children (pending l s) (TopHash.slot s)) := by
  rw [pending_children l s (Occupied.fits both.1 valid (by omega) (by omega))
    (Occupied.fits both.2 valid (by omega) (by omega))]
  exact both
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open OwnerMatched (Scanned)
variable {l : Layer} {s t u : MachineState} {a : Account} {i j n r : ℕ} {b : Word}

theorem scan_links (valid : Account.Valid l a) (bound : i < count l)
    (lt : n < capacity l i) (ptr : (s.getReg .x4).toNat < 0xc0000)
    (base : s.getReg .x16 = lists l i) (dst : s.getReg .x8 = record l i n)
    (out : Scanned b r s t n) : KeepsLinks l a s t := by
  rintro j lo hi x ⟨k,hk,rfl⟩
  have high : j < count l := by omega
  have old := hk.trans_le (valid.length j lo high)
  have ok := room_live high old (latest l j k)
  have boundX := ok.bounds high
  have sep : record l j k + 16 ≠ s.getReg .x4 := by
    intro eq
    have same := congrArg BitVec.toNat eq
    rw [ok.middle high] at same
    omega
  obtain ⟨u,found,_,after⟩ := out.scan
  rw [after _ sep]
  rcases found with ⟨_,_,mem⟩ | ⟨d,hd,_,_,_,mem⟩
  · exact mem _
  have previous : TopTwins.slot s d = record l i d := by
    rw [TopTwins.slot,base]; rfl
  rw [mem,dst,previous,if_neg (middle_ne_tag high bound old lt),
    if_neg (middle_ne_tag high bound old (hd.trans lt))]
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (count seekPC)
open OwnerMatched.Meter (pending resumed)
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
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count seekPC)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
variable {l : Layer} {s t u : MachineState} {a : Account} {j k n : ℕ}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word} {x : Word}

theorem Room.off_head (r : Room l k x) (hi : k < count l) (row : j = 2 ∨ j = 3)
    (i : Fin 128) : x+16 ≠ alignToDword (head l j i) := by
  have hj := (wide l row).1
  intro e
  have same := congrArg BitVec.toNat e
  rw [r.middle hi,alignToDword_toNat] at same
  rcases lt_trichotomy k j with lt|rfl|gt
  · have edge := monotone (show k+1 ≤ j from lt) hj.le
    rw [list_step hi] at edge
    rw [head_num hj] at same
    have := r.hi
    omega
  · rw [head_num hi] at same
    have := r.hi
    omega
  · have edge := monotone (show j+1 ≤ k from gt) hi.le
    have := (head_span (l := l) row i).2
    have := r.lo
    omega

theorem Resident.off_end (b : Resident l j n s ps ends) (i : Fin 128)
    (hi : k < count l) (size : a.len k ≤ capacity l k) (hx : Occupied l a k x) :
    x+16 ≠ alignToDword (ends i) := by
  rcases (b.bank.chain i).end_cases with eq|⟨y,hy,eq⟩
  · rw [eq]
    exact (room_live hi size hx).off_head hi b.row i
  have liveY := b.bank.used i y hy
  have ok := room_live b.valid b.size liveY
  have tag : alignToDword (y+28) = y+24 := by
    apply BitVec.eq_of_toNat_eq
    have := ok.bounds b.valid
    have := ok.align
    rw [alignToDword_toNat,ok.link b.valid,BitVec.toNat_add_of_lt (by
      change y.toNat + 24 < 2^64; omega)]
    change _ = y.toNat + 24
    omega
  rw [eq,tag]
  obtain ⟨r,hr,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := liveY
  exact middle_ne_tag hi b.valid (hr.trans_le size) (hv.trans_le b.size)

theorem Forest.after_append (f : Forest l a s) (b : Resident l j n s ps ends)
    (i : Fin 128) (v : BitVec 32) (write : u.mem = (s.setWord32 (ends i) v).mem)
    (out : OwnerMatched.Written (seekPC l) (matched l) u t)
    (low : (u.getReg .x4).toNat < 0xc0000) : Forest l a t := by
  refine f.move ?_ f.valid rfl
  intro k lo hi x hx
  have high : k < count l := by omega
  have len := f.valid.length _ lo high
  have ok := room_live high len hx
  have ne : x+16 ≠ u.getReg .x4 := by
    intro e
    rw [← e,ok.middle high] at low
    have := ok.bounds high
    omega
  rw [out.mem,if_neg ne]
  have e : u.getMem (x+16) = (s.setWord32 (ends i) v).getMem (x+16) := congrFun write _
  rw [e,WordMem.setWord32_eq]
  exact MachineState.getMem_setMem_ne (b.off_end i high len hx)
end

end Alias29.U2752.LogHeap.Meter
