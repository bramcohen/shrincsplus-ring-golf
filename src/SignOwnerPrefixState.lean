import SignOwnerPrefixScan

/-! The changing prefix is before OUT. The right sibling and the
children's filtered lists are beyond OUT. Preserve them while STEP,
CUR, END and twin flags change. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open TopBatch (w read small)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {s t u : MachineState} {h : Tree} {i : Nat} {p : Word}

variable {l : HT3.Loop.Layout} {r n j : Nat} {q : Hash}

structure Active (h : Tree) (l : HT3.Loop.Layout) (r i : Nat) (s : MachineState) : Prop where
  state : RowState s i
  input : HT3.Loop.Input l 0x101040 128 s
  addr : l.f = 0x101080
  kids : l.kids = 0x101100
  link : read s (0x101040+16) = 0x101080
  low : 0x104000 ≤ l.a
  high : l.d ≤ 0x800000
  count : l.r ≤ l.cap
  enough : l.a+64*l.cap ≤ l.d
  last : read s (0x101080+8) = l.a+32*l.cap
  later : l.d+4*l.cap ≤ (Batch.first s).toNat
  cols : Suffix s (Batch.first s) (Batch.limit s) r

theorem Active.last_input (a : Active h l r i s) (pc : s.pc = loc h.seek 150) :
    Last h l 0x101040 128 r s :=
  ⟨pc,a.input,a.addr,a.state.rootEq,a.link,a.low,a.high,a.later,a.cols⟩

theorem Active.room (a : Active h l r i s) (test : ¬ full s = true) : l.r < l.cap := by
  have endEq := a.input.endEq
  have bound := a.count
  rw [a.addr] at endEq
  by_contra nope
  have eq : l.r = l.cap := by omega
  apply test
  rw [full,field,field,a.state.frame]
  change (!(TopCombine.read s (w (0x101080+4))).ult
    (TopCombine.read s (w (0x101080+8)))) = true
  rw [TopBatch.word_read,TopBatch.word_read,endEq,a.last,eq]
  simp [BitVec.ult]

def size (l : HT3.Loop.Layout) (n : Nat) (ok : l.a+32*n ≤ l.d) : HT3.Loop.Layout :=
  { l with r := n, slots := ⟨l.slots.1,ok⟩ }

def changedRegs := TopSeek.scratch ++ HT3.Matched.changed

structure Frame (l : HT3.Loop.Layout) (s t : MachineState) : Prop where
  regs : RegsPreserved changedRegs s t
  frame : t.getReg .x4 = s.getReg .x4
  mem : ∀ x : Word, (x.toNat < 0x2000 ∨ 0x2060 ≤ x.toNat) → x ≠ node →
    x ≠ node+24 → (x.toNat < l.a ∨ l.d ≤ x.toNat) → t.getMem x = s.getMem x

theorem Frame.kept (keep : Kept s t) (ptr : t.getReg .x4 = s.getReg .x4) : Frame l s t :=
  ⟨fun _ ne => keep.regs _ (fun a => ne (List.mem_append.mpr (.inl a))),ptr,
    fun x _ _ _ _ => congrFun keep.mem x⟩

theorem Change.frameOf (c : Change s t) : Frame l s t :=
  ⟨fun _ ne => c.regs _ (fun a => ne (List.mem_append.mpr (.inl a))),c.frame,
    fun x _ _ ne _ => c.mem x ne⟩

theorem Frame.trans {l' : HT3.Loop.Layout} (a : Frame l s t) (b : Frame l' t u)
    (firstEq : l'.a = l.a) (lastEq : l'.d = l.d) : Frame l s u :=
  ⟨a.regs.trans b.regs (fun _ e => e) (fun _ e => e),b.frame.trans a.frame,
    fun x p d e j => (b.mem x p d e (by rw [firstEq,lastEq]; exact j)).trans (a.mem x p d e j)⟩

theorem Frame.before (f : Frame l s t) (z : Nat)
    (bound : z < l.a) (hi : z ≤ 2^24)
    (whereAt : (0x101040 ≤ z ∧ z < 0x101080) ∨ (0x101088 ≤ z ∧ z < 0x101098) ∨
      0x1010a0 ≤ z) : read t z = read s z := by
  have al : (alignToDword (w z)).toNat = z-z%8 := by rw [alignToDword_toNat,small hi]
  have neq : alignToDword (w z) ≠ node := by
    rw [Ne,← BitVec.toNat_inj,al,show node.toNat = 0x101080 from rfl]; omega
  have ne2 : alignToDword (w z) ≠ node+24 := by
    rw [Ne,← BitVec.toNat_inj,al,show (node+24).toNat = 0x101098 from rfl]; omega
  rw [TopBatch.read,TopBatch.read,MachineState.getWord32,MachineState.getWord32,
    f.mem _ (by omega) neq ne2 (.inl (by omega))]

theorem Frame.after (f : Frame l s t) (low : 0x104000 ≤ l.a)
    (p : Word) (ge : l.d+4*l.cap ≤ p.toNat) (cap : 0 < l.cap) (al : p.toNat%4=0) :
    TopCombine.read t p = TopCombine.read s p := by
  have := l.slots.2
  have atLeast : l.d ≤ (alignToDword p).toNat := by rw [alignToDword_toNat]; omega
  have ne : alignToDword p ≠ node := by
    rintro e; rw [e,show node.toNat = 0x101080 from rfl] at atLeast; omega
  have ne2 : alignToDword p ≠ node+24 := by
    rintro e; rw [e,show (node+24).toNat = 0x101098 from rfl] at atLeast; omega
  rw [TopCombine.read,TopCombine.read,MachineState.getWord32,MachineState.getWord32,
    f.mem _ (by omega) ne ne2 (.inr atLeast)]

theorem Frame.pointer (f : Frame l s t) (low : 0x104000 ≤ l.a)
    (z : Nat) (ge : l.d+4*l.cap ≤ z) (hi : z ≤ 2^24) (cap : 0 < l.cap) (al : z%4=0) :
    read t z = read s z := by
  have same := f.after low (w z) (by rw [small hi]; exact ge) cap (by rw [small hi]; exact al)
  simpa only [TopCombine.read,TopBatch.read,BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using congrArg BitVec.toNat same

theorem Frame.lane (f : Frame l s t) (low : 0x104000 ≤ l.a)
    (p : Word) (whereAt : p = 0x101100 ∨ p = 0x101140) (ok : Lane s p) : Lane t p := by
  have a : TopSeek.first t p = TopSeek.first s p := by
    rw [TopSeek.first,TopSeek.first,f.mem _ _ _ _ (.inl _)]
    all_goals rcases whereAt with rfl|rfl <;> first | decide | exact lt_of_lt_of_le (by decide) low
  have b : word t p 44 = word s p 44 := by
    rw [word,word,f.mem _ _ _ _ (.inl _)]
    all_goals rcases whereAt with rfl|rfl <;> first | decide | exact lt_of_lt_of_le (by decide) low
  exact ⟨ok.span,by rw [a]; exact ok.start,by rw [b]; exact ok.stop,
    by rw [b]; exact ok.reserve,by rw [a,b]; exact ok.order⟩

theorem Active.renew (a : Active h l r i s) (f : Frame l s t)
    (step : field t 24 = w j) (bound : j ≤ 2^21)
    (cur : field t 28 = 0 ∨ (Point (field t 28) ∧ j < 2^21))
    (base : read t l.f = l.a) (used : read t (l.f+4) = l.a+32*n)
    (le : n ≤ l.cap) (room : l.a+32*n ≤ l.d) :
    Active h (size l n room) r j t := by
  have z := a.input
  have lo := a.low
  have hi := a.high
  have al := a.addr
  have kids := a.kids
  have enough := a.enough
  have saved (x : Nat) (ok : (0x101040 ≤ x ∧ x < 0x101080) ∨
      (0x101088 ≤ x ∧ x < 0x101098) ∨ (0x1010a0 ≤ x ∧ x < 0x101180)) :
      read t x = read s x := f.before x (by omega) (by omega) (by omega)
  have ptr := f.frame.trans a.state.frame
  have same : field t 16 = field s 16 := by
    unfold field word
    rw [ptr,a.state.frame,f.mem _ (by decide) (by decide) (by decide)
      (.inl (lt_of_lt_of_le (by decide) lo))]
  have row : RowState t j :=
    ⟨ptr,(f.regs _ (by decide)).trans a.state.rootEq,(f.regs _ (by decide)).trans a.state.mode,
      same.trans a.state.kids,step,bound,cur,f.lane lo _ (.inl rfl) a.state.left,
      f.lane lo _ (.inr rfl) a.state.right⟩
  have firstEq : Batch.first t = Batch.first s := by
    change TopCombine.read t (w (0x1010c0+48)) = TopCombine.read s (w (0x1010c0+48))
    rw [TopBatch.word_read,TopBatch.word_read,saved _ (by decide)]
  have limitEq : Batch.limit t = Batch.limit s := by
    change TopCombine.read t (w (0x1010c0+52)) = TopCombine.read s (w (0x1010c0+52))
    rw [TopBatch.word_read,TopBatch.word_read,saved _ (by decide)]
  refine ⟨row,?_,al,kids,(saved _ (by decide)).trans a.link,lo,hi,le,enough,
    (saved _ (by decide)).trans a.last,by rw [firstEq]; exact a.later,?_⟩
  · have ports := z.ports
    refine ⟨⟨z.parent,z.aligned,?_,z.fit⟩,f.frame.trans z.frame,
      by rw [row.frame,row.rootEq]; decide,by rw [row.mode]; decide,
      ⟨(f.regs _ (by decide)).trans ports.mode,(f.regs _ (by decide)).trans ports.src,
        (f.regs _ (by decide)).trans ports.bytes,(f.regs _ (by decide)).trans ports.dst,
        (f.regs _ (by decide)).trans ports.radix⟩,z.capacity,base,used,
      (saved (l.f+16) (by omega)).trans z.kids,(saved (l.f+20) (by omega)).trans z.parentEq,
      (saved _ (by decide)).trans z.modulus,(saved (l.f+48) (by omega)).trans z.out,
      (saved (l.f+52) (by omega)).trans z.empty,(saved (l.f+56) (by omega)).trans z.stop,
      (saved (l.kids+48) (by omega)).trans z.leftStart,
      (saved (l.kids+52) (by omega)).trans z.leftEnd,
      (saved (l.kids+112) (by omega)).trans z.rightStart,
      (saved (l.kids+116) (by omega)).trans z.rightEnd,?_,?_⟩
    · change l.a+32*(n+l.cap) ≤ l.d; omega
    · intro k lt
      change k < l.m at lt
      change TopHash.Span (w (read t (l.row k))) 32
      obtain ⟨align,after,lim⟩ := l.left
      unfold TopBatch.Next.Layout.row
      rw [f.pointer lo _ (by omega) (by omega) z.capacity (by omega)]
      exact z.left k lt
    · intro k lt
      change k < l.n at lt
      change TopHash.Span (w (read t (l.col k))) 32
      obtain ⟨align,after,lim⟩ := l.right
      unfold TopBatch.Next.Layout.col
      rw [f.pointer lo _ (by omega) (by omega) z.capacity (by omega)]
      exact z.right k lt
  · rw [firstEq,limitEq]
    have cols := a.cols
    refine ⟨cols.low,cols.space,cols.last,?_⟩
    intro x start finish align
    rw [f.after lo _ (le_trans a.later start) z.capacity align]
    exact cols.valid x start finish align

theorem Active.changed (a : Active h l r i s) (f : Change s t)
    (step : field t 24 = w j) (bound : j ≤ 2^21)
    (cur : field t 28 = 0 ∨ (Point (field t 28) ∧ j < 2^21)) : Active h l r j t := by
  have same (z : Nat) (eq : z = l.f ∨ z = l.f+4) : read t z = read s z := by
    rw [TopBatch.read,TopBatch.read,MachineState.getWord32,MachineState.getWord32,
      f.mem _ (by rcases eq with rfl|rfl <;> rw [a.addr] <;> decide)]
  exact a.renew f.frameOf step bound cur ((same _ (.inl rfl)).trans a.input.start)
    ((same _ (.inr rfl)).trans a.input.endEq) a.count l.slots.2

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
