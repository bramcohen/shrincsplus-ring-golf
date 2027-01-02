import SignLogCapLowerEffect2752
import SignLogCapLowerTable2752
import SignRouteOfferLoop
import SignLogCapLowerBucket2752
import SignLogCapLowerVisit2752

namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Transfer Safe)
open LowerFrames (addr addr_nat count count_le base)
open OwnerMatched.Meter (Effect)
variable {l : Layer} {s t : MachineState} {j n : Nat}

theorem protected_save (e : Effect l s t) (hi : j < count l)
    (ptr : s.getReg .x4 = addr j) (st : TopHash.start s = lists l j)
    (fin : TopHash.slot s = record l j n) (lt : n < capacity l j) :
    Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 := by
  have upper := hi.trans_le (count_le l)
  have loc : 0x92000 ≤ (s.getReg .x4).toNat ∧ (s.getReg .x4).toNat < 0xb2000 := by
    rw [ptr,addr_nat upper.le,base]
    omega
  have lo : 0xc0000 ≤ (TopHash.start s).toNat := by rw [st]; exact (list_span hi.le).1
  have endOk : (TopHash.slot s).toNat + 32 ≤ 0xfcf000 := by
    rw [fin]; exact ((room_live hi lt (latest l j n)).bounds hi).2
  have keep (x : Word) (hx : Safe x ∨ x = 0xb2000 ∨ x = 0xb2010 ∨ x = 0x18f8) :
      t.getMem x = s.getMem x := by
    have range : x.toNat < 0x2000 ∨ (0x10000 ≤ x.toNat ∧ x.toNat < 0x80000) ∨
        (0xb2000 ≤ x.toNat ∧ x.toNat < 0xc0000) ∨ 0xff6000 ≤ x.toNat := by
      rcases hx with ok | rfl | rfl | rfl
      · unfold Safe at ok; omega
      all_goals decide
    exact e.mem x (by omega) (by intro eq; rw [eq] at range; omega) (by omega)
  exact ⟨⟨e.regs _ (by decide),keep _ (.inr (.inl rfl)),keep _ (.inr (.inr (.inl rfl))),
    fun x hx => keep x (.inl hx)⟩,keep _ (.inr (.inr (.inr rfl)))⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending missPC)
open LogHeads.Append (parent pointer Outcome)
open LogHeads.Scan (saved)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC addr)
open OwnerMatched.Meter (pending pending_label pending_bucket)
variable {l : Layer} {s t : MachineState} {j m : Nat} {a : Account}
    {x y : Word} {ans : BitVec 256}

theorem Arena.hash (base : Arena l a s) (f : TopHash.Frame s t) : Arena l a t :=
  base.above (fun _ hi => f.mem _ (.inr (by omega))) base.valid rfl

def IndexedResult (l : Layer) (j : Nat) (a : Account) (s t : MachineState) : Prop :=
  ∃ u last xs, Outcome (LogHeads.Append.loaded (appending l s)) u last xs 256 ∧
    ((t = u ∧ t.pc = missPC l ∧ t.mem = s.mem) ∨
     (t.pc = TopSeek.loc (seekPC l) 18 ∧
      u.mem = (s.setWord32 last ((s.getReg .x8).truncate 32)).mem ∧
      OwnerMatched.Written (seekPC l) (matched l) u t ∧
      Inside l j last ∧ (∃ i : Fin 128, pointer t (record l j (a.len j)+24) = BitVec.ofNat 64 i.val) ∧
      Arena l (a.bump j) t))

theorem Arena.indexed_save (base : Arena l a s) (data : TopHash.Parsed s t ans x y)
    (row : j = 2 ∨ j = 3) (free : a.len j < capacity l j)
    (tab : HT3.Matched.Table t (a.len j) m) (small : m ≤ 128)
    (slot : TopHash.slot t = record l j (a.len j)) (pair : Both l a j (x,y))
    (ptr : t.getReg .x4 = addr j) (mode : t.getReg .x7 = 0)
    (parentEq : TopHash.parent t = t.getReg .x6)
    (limit : pointer t (t.getReg .x4 + 8) = heads l j) :
    ∃ u cost, Steps SignerLog.image (pending l t) cost cost u ∧ cost ≤ 2571 ∧
      IndexedResult l j a (pending l t) u := by
  have stage := (base.hash data.toFrame).stage row free tab.space slot
    (by rw [data.left,data.right]; exact pair)
  obtain ⟨i,reg,tag,zero⟩ := pending_label l data tab small
  have headEq := pending_bucket l tab.space i reg limit
  have node : (pending l t).getReg .x4 = addr j := ptr
  have access : accessValid ((pending l t).getReg .x4 + 20) 4 = true ∧
      accessValid ((pending l t).getReg .x4 + 8) 4 = true ∧
      ((pending l t).getReg .x4).toNat < 0xc0000 := by
    rw [node]; rcases row with rfl|rfl <;> decide
  have frame : TopTwins.Frame (pending l t) := by
    constructor <;> rw [node] <;> rcases row with rfl|rfl <;> decide
  have near : parent (pending l t) = (pending l t).getReg .x6 :=
    (OwnerMatched.Meter.node l tab.space).2.trans parentEq
  obtain ⟨v,u,c,d,xs,run,bound,out,miss|saved⟩ :=
    stage.append i rfl access.1 access.2.1 near headEq free slot zero mode frame access.2.2
  · exact ⟨_,_,run,bound,_,_,_,out,.inl miss⟩
  obtain ⟨pos,write,done,inside,keep,arena⟩ := saved
  rw [slot] at tag
  exact ⟨_,_,run,bound,_,_,_,out,.inr ⟨pos,write,done,inside,⟨i,keep.trans tag⟩,arena⟩⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending)
open LogHeads.Append (Outcome)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC)
open LowerFrames (count)
open WordMem
variable {l : Layer} {s t u : MachineState} {j : Nat} {d : Word} {xs : List Word}

def OffArena (x : Word) := x.toNat < 0xc0000 ∨ 0xfcf000 ≤ x.toNat

theorem Inside.keep (hi : j < count l) (inside : Inside l j d)
    (v : BitVec 32) (write : u.mem = (s.setWord32 d v).mem)
    (x : Word) (hx : OffArena x) : u.getMem x = s.getMem x := by
  have lo := (list_span hi.le).1.trans inside.lo
  have high := inside.hi.trans (list_span (l := l) (j := j+1) hi).2.1
  have ne : x ≠ alignToDword d := by
    intro eq
    unfold OffArena at hx
    rw [eq,alignToDword_toNat] at hx
    omega
  have e : u.getMem x = (s.setWord32 d v).getMem x := congrFun write _
  rw [e,WordMem.setWord32_eq]
  exact MachineState.getMem_setMem_ne ne

structure Posted (s t : MachineState) : Prop where
  regs : RegsPreserved (.x1 :: .x9 :: LogHeads.Append.clobber) s t
  start : TopHash.start t = TopHash.start s
  finish : (TopHash.slot t).toNat = (s.getReg .x8).toNat + 32
  mem : ∀ x : Word, OffArena x → x ≠ s.getReg .x4 → t.getMem x = s.getMem x

theorem posted (out : Outcome (LogHeads.Append.loaded (appending l s)) u d xs 256)
    (hi : j < count l) (inside : Inside l j d)
    (write : u.mem = (s.setWord32 d ((s.getReg .x8).truncate 32)).mem)
    (done : OwnerMatched.Written (seekPC l) (matched l) u t)
    (low : (s.getReg .x4).toNat < 0xc0000)
    (small : (s.getReg .x8).toNat + 32 ≤ 0xfcf000) : Posted s t := by
  have node : u.getReg .x4 = s.getReg .x4 := out.regs .x4 (by decide)
  have endReg : t.getReg .x4 = s.getReg .x4 := (done.regs .x4 (by decide)).trans node
  have dst : u.getReg .x8 = s.getReg .x8 := out.regs .x8 (by decide)
  have keep := inside.keep hi _ write
  have atEnd : t.getMem (s.getReg .x4) = replaceWord32 (s.getMem (s.getReg .x4)) 1
      ((s.getReg .x8 + 32).truncate 32) := by
    rw [done.mem,node,if_pos rfl,TopTwins.endWord,node,dst,keep _ (.inl low)]
  constructor
  · intro r hr
    have pre : (LogHeads.Append.loaded (appending l s)).getReg r = s.getReg r := by
      cases r <;> first | exact absurd (by decide) hr | rfl
    exact (done.regs r (by cases r <;> first | decide | exact absurd (by decide) hr)).trans
      ((out.regs r (by simp only [List.mem_cons] at hr; tauto)).trans pre)
  · rw [TopHash.start,TopHash.start,endReg,atEnd,(extractWord32_replaceWord32_other _ _).2]
  · rw [TopHash.slot,endReg,atEnd,(extractWord32_replaceWord32_same _ _).2,
      BitVec.zeroExtend,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by change (s.getReg .x8).toNat + 32 < 2^64; omega)]
    change ((s.getReg .x8).toNat + 32) % 2^32 = _
    omega
  · intro x hx ne
    rw [done.mem,node,if_neg ne,keep _ hx]
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (seekPC)
open OwnerMatched.Meter (pending)
open LowerFrames (count)
open WordMem
open OwnerMatched.Meter (Effect)
open TopHash (start slot)
variable {l : Layer} {s t u : MachineState} {j n : Nat}

def Untouched (x : Word) := OffArena x ∧
  (x.toNat < 0x2000 ∨ 0x2060 ≤ x.toNat ∨ x = 0x2008)

structure Returned (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = TopSeek.loc (seekPC l) 18
  regs : RegsPreserved (.x1 :: .x26 :: TopHash.clobber) s t
  flag : t.getReg .x26 = s.getReg .x26 ∨ t.getReg .x26 = 1
  startEq : TopHash.start t = TopHash.start s
  finish : (slot t).toNat = (slot s).toNat + 32
  mem : ∀ x, Untouched x → x ≠ s.getReg .x4 → t.getMem x = s.getMem x

theorem returned_deep (e : Effect l s t) (hi : j < count l)
    (st : TopHash.start s = lists l j) (fin : slot s = record l j n) (lt : n < capacity l j) :
    Returned l s t := by
  refine ⟨e.pc,e.regs,e.flag,e.startEq,e.finish,?_⟩
  rintro x ⟨off,hx⟩ ne
  rcases hx with low|high|rfl
  · apply e.mem x (.inl low) ne
    rw [st]; have := (list_span hi.le).1; omega
  · apply e.mem x (.inr high) ne
    rw [st,fin]
    have := (list_span hi.le).1
    have := (room_live hi lt (latest l j n)).bounds hi
    unfold OffArena at off
    omega
  · exact e.tree

theorem untouched_pending (space : TopHash.Space s) (hi : j < count l)
    (fin : slot s = record l j n) (lt : n < capacity l j)
    (x : Word) (off : OffArena x) : (pending l s).getMem x = s.getMem x := by
  apply OwnerMatched.Meter.away l space
  rw [fin]
  have := (room_live hi lt (latest l j n)).bounds hi
  unfold OffArena at off
  omega

theorem returned_index (space : TopHash.Space s) (hi : j < count l)
    (fin : slot s = record l j n) (lt : n < capacity l j)
    (f : TopHash.Frame s t) (post : Posted (pending l t) u)
    (pc : u.pc = TopSeek.loc (seekPC l) 18) : Returned l s u := by
  obtain ⟨room,dst,_⟩ := space.move f
  have reg := f.regs .x4 (by decide)
  have ptr : (pending l t).getReg .x4 = s.getReg .x4 := reg
  have keep := untouched_pending (l := l) room hi (dst.trans fin) lt
  have regs : RegsPreserved (.x1 :: TopHash.clobber) s u := by
    intro z hz
    have pre : (pending l t).getReg z = t.getReg z := by
      cases z <;> first | exact absurd (by decide) hz | rfl
    have mid := post.regs z (by
      simp only [TopHash.clobber,LogHeads.Append.clobber,List.mem_cons,List.not_mem_nil] at hz ⊢
      tauto)
    exact mid.trans (pre.trans (f.regs z (by simp only [List.mem_cons] at hz; tauto)))
  refine ⟨pc,fun z hz => regs z (by simp only [List.mem_cons] at hz ⊢; tauto),
    .inl (regs _ (by decide)),?_,?_,?_⟩
  · rw [post.start,TopHash.start,TopHash.start,ptr,← reg,OwnerMatched.Meter.away l room _
      (.inl (by have := room.nodeBefore; omega)),reg,f.mem _ (.inr space.nodeFrame.lo)]
  · rw [post.finish,show (pending l t).getReg .x8 = slot t from rfl,dst]
  · rintro x ⟨off,hx⟩ ne
    rw [post.mem _ off (by rw [ptr]; exact ne),keep x off]
    rcases hx with low|high|rfl
    · exact f.mem _ (.inl low)
    · exact f.mem _ (.inr high)
    · exact f.tree
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending missPC)
open LogHeads.Append (Outcome)
open LowerFrames (addr)
open OwnerMatched.Meter (pending)
open LowerFrames (count)
open WordMem
open TopHash (slot)
open Signer.Scan.Attached.Route.LowerCall (Safe Transfer Stop Again)
open Uniform2752.Digest (Place)
open LowerFrames (count_le addr_nat base)
variable {l : Layer} {s t u : MachineState} {j n : Nat} {d : Word} {xs : List Word}

theorem off_transfer (ptr : s.getReg .x4 = addr j) (high : j < 1984)
    (reg : t.getReg .x2 = s.getReg .x2)
    (mem : ∀ x, Untouched x → x ≠ s.getReg .x4 → t.getMem x = s.getMem x) :
    Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 := by
  have bound : 0x92000 ≤ (s.getReg .x4).toNat ∧ (s.getReg .x4).toNat < 0xb2000 := by
    rw [ptr,addr_nat high.le,base]
    omega
  have keep (x : Word) (hx : Safe x ∨ x = 0xb2000 ∨ x = 0xb2010 ∨ x = 0x18f8) :
      t.getMem x = s.getMem x := by
    have range : x.toNat < 0x2000 ∨ (0x10000 ≤ x.toNat ∧ x.toNat < 0x80000) ∨
        (0xb2000 ≤ x.toNat ∧ x.toNat < 0xc0000) ∨ 0xff6000 ≤ x.toNat := by
      rcases hx with ok | rfl | rfl | rfl
      · unfold Safe at ok; omega
      all_goals decide
    exact mem _ (by unfold Untouched OffArena; omega) (by intro eq; rw [eq] at range; omega)
  exact ⟨⟨reg,keep _ (.inr (.inl rfl)),keep _ (.inr (.inr (.inl rfl))),
    fun x hx => keep x (.inl hx)⟩,keep _ (.inr (.inr (.inr rfl)))⟩

theorem Returned.transfer (e : Returned l s t) (ptr : s.getReg .x4 = addr j)
    (hi : j < count l) : Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 :=
  off_transfer ptr (hi.trans_le (count_le l)) (e.regs _ (by decide)) e.mem

theorem miss_index (p : Place) (ctrl : s.getReg .x3 = 0xb2000)
    (ptr : s.getReg .x4 = addr j) (hi : j < count l)
    (space : TopHash.Space s) (fin : slot s = record l j n) (lt : n < capacity l j)
    (f : TopHash.Frame s t)
    (out : Outcome (LogHeads.Append.loaded (appending l (pending l t))) u d xs 256)
    (pc : u.pc = missPC l) (mem : u.mem = (pending l t).mem) :
    Transfer s u ∧ u.getMem 0x18f8 = s.getMem 0x18f8 ∧ Stop p l u ∧ ∀ h v, ¬Again h l u v := by
  have reg : u.getReg .x2 = t.getReg .x2 := out.regs .x2 (by decide)
  have control : u.getReg .x3 = t.getReg .x3 := out.regs .x3 (by decide)
  obtain ⟨room,dst,_⟩ := space.move f
  have keep := untouched_pending (l := l) room hi (dst.trans fin) lt
  have same (x : Word) (hx : Untouched x) (_ : x ≠ s.getReg .x4) : u.getMem x = s.getMem x := by
    refine (congrFun mem x).trans ((keep x hx.1).trans ?_)
    rcases hx.2 with low|high|rfl
    · exact f.mem _ (.inl low)
    · exact f.mem _ (.inr high)
    · exact f.tree
  obtain ⟨tr,pad⟩ := off_transfer ptr (hi.trans_le (count_le l))
    (reg.trans (f.regs .x2 (by decide))) same
  exact ⟨tr,pad,miss_stop p (control.trans ((f.regs .x3 (by decide)).trans ctrl)) pc⟩
end

end Alias29.U2752.LogHeap.Meter
