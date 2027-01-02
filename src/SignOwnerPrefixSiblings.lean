import SignOwnerPrefixFinish

/-! Input at the right child's full handler. The addresses below are
the installed owner layout shared by all three heights. The second
child starts 72*9667 bytes after the first. The next two frames use
capacity 2319. All assumptions refer to the incoming state. -/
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

variable {g : HT3.Loop.Layout} {ys : TopBatch.Items} {b c : Nat}

def childA : Nat := 0x257db0
def childB : Nat := 0x2809e8

theorem allocation :
    childA = 0x104000 + 2*72*9667 ∧ childB = childA + 72*2319 ∧
    childA+64*2319 = 0x27c170 ∧ childB+64*2319 = 0x2a4da8 :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- START and COMPLETE are byte addresses, even when the output
pointer list is empty. -/
structure Child (s : MachineState) (f a : Nat) : Prop where
  start : read s f = a
  complete : ∃ n ≤ 2319, read s (f+44) = a+32*n

structure Both (h : Tree) (l g : HT3.Loop.Layout) (i : Nat) (s : MachineState) : Prop
    extends RightChild h g s where
  left : HT3.Loop.Input l 0x101040 128 (s.setReg .x4 0x101080)
  leftFrame : l.f = 0x101080
  leftKids : l.kids = 0x101100
  start : l.a = 0x104000
  out : l.d = 0x104000 + 64*9667
  capacity : l.cap = 9667
  fits : l.r ≤ l.cap
  limit : read s (0x101080+8) = 0x104000 + 32*9667
  rightStart : g.a = 0x104000 + 72*9667
  rightOut : g.d = 0x104000 + 72*9667 + 64*9667
  rightCapacity : g.cap = 9667
  firstList : l.l = 0x27c170
  secondList : l.q = 0x2a4da8
  childL : Child s 0x101100 childA
  childR : Child s 0x101140 childB
  step : read s (0x101080+24) = i
  bound : i < 2^21
  cursor : let cur := read s (0x101080+28)
           cur = 0 ∨ ∃ j ≤ 2319, cur = childA+32*j ∨ cur = childB+32*j

private theorem point {z a : Nat} (base : a = childA ∨ a = childB)
    (pos : z ≤ 2319) : Point (w (a+32*z)) ∧ (w (a+32*z)).toNat+32 ≤ 2^24 := by
  simp only [childA,childB] at base
  have smallA : a+32*z ≤ 2^24 := by omega
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> rw [small smallA] <;> omega

private theorem lane {f a : Nat} (frame : f = 0x101100 ∨ f = 0x101140)
    (base : a = childA ∨ a = childB) (data : Child s f a) : Lane s (w f) := by
  obtain ⟨n,nle,stop⟩ := data.complete
  have align : f%8 = 0 := by omega
  have bound : f ≤ 2^24 := by omega
  have first : TopSeek.first s (w f) = w a := by
    rw [first_eq,HT3.Loop.field s _ align bound, Nat.add_zero,data.start]
  have last : word s (w f) 44 = w (a+32*n) := by
    rw [HT3.Loop.field s _ align bound,stop]
  have begin := (point (z := 0) base (by decide)).1
  have endAt := point base nle
  rw [Nat.mul_zero,Nat.add_zero] at begin
  refine ⟨by rw [Span,small bound]; unfold MEMORY_BYTES; omega,by rw [first]; exact begin,
    by rw [last]; exact endAt.1,by rw [last]; exact endAt.2,?_⟩
  simp only [childA,childB] at base
  rw [first,last,small (by omega),small (by omega)]; omega

private theorem saved (a : Both h l g i s)
    (out : OwnerLoop.Batch q h.seek 90 g 0x101040 128 s t ys b c)
    (z : Nat) (al : z%4 = 0)
    (valid : (0x101040 ≤ z ∧ z < 0x1010c0) ∨ (0x101100 ≤ z ∧ z < 0x101180)) :
    read t z = read s z := by
  have lo := a.low
  have f := a.node
  exact out.unchanged _ ⟨al,by omega⟩ (by omega) (by omega) (by omega)
    (by omega) (.inl (by omega))

theorem Both.active (a : Both h l g i s)
    (out : OwnerLoop.Batch q h.seek 90 g 0x101040 128 s t ys b c) :
    Active h l (TopBatch.survivors ys).length i t := by
  have z := a.left
  have x := a.toRightChild.exit out
  have keep := saved a out
  have lf := a.leftFrame
  have lk := a.leftKids
  have fields (off : Nat) (al : off%4=0) (hi : off < 64) :
      field t off = w (read s (0x101080+off)) := by
    rw [field,x.frame]
    change word t (w 0x101080) off = _
    rw [HT3.Loop.field t _ (by decide) (by decide),keep _ (by omega) (by omega)]
  have child (f base : Nat) (valid : f = 0x101100 ∨ f = 0x101140) (v : Child s f base) :
      Child t f base := by
    obtain ⟨n,nle,stop⟩ := v.complete
    exact ⟨(keep _ (by omega) (by omega)).trans v.start,n,nle,
      (keep _ (by omega) (by omega)).trans stop⟩
  have start := a.start
  have cap := a.capacity
  have stop := a.out
  have rightStart := a.rightStart
  have rightStop := a.rightOut
  have rightCap := a.rightCapacity
  have kids : read s (0x101080+16) = 0x101100 := by
    rw [← lf,← lk]
    exact z.kids
  have step : field t 24 = w i := by rw [fields 24 (by decide) (by decide),a.step]
  have row : RowState t i := by
    refine ⟨x.frame,x.root,x.mode,by rw [fields 16 (by decide) (by decide),kids]; rfl,
      step,a.bound.le,?_,?_,?_⟩
    · rw [fields 28 (by decide) (by decide)]
      rcases a.cursor with none|⟨k,le,eq|eq⟩
      · exact .inl (by rw [none]; rfl)
      · exact .inr ⟨by rw [eq]; exact (point (a := childA) (.inl rfl) le).1,a.bound⟩
      · exact .inr ⟨by rw [eq]; exact (point (a := childB) (.inr rfl) le).1,a.bound⟩
    · exact lane (f := 0x101100) (.inl rfl) (.inl rfl) (child _ _ (.inl rfl) a.childL)
    · exact lane (f := 0x101140) (.inr rfl) (.inr rfl) (child _ _ (.inr rfl) a.childR)
  refine ⟨row,?_,lf,lk,x.child,by omega,by omega,a.fits,by omega,?_,?_,x.right⟩
  · have ports := a.input.ports
    refine ⟨z.toBounds,x.frame.trans (by rw [lf]; rfl),
      by rw [x.frame,x.root]; decide,by rw [x.mode]; decide,
      ⟨(out.regs _ (by decide)).trans ports.mode,(out.regs _ (by decide)).trans ports.src,
        (out.regs _ (by decide)).trans ports.bytes,(out.regs _ (by decide)).trans ports.dst,
        out.radix⟩,z.capacity,
      (keep l.f (by omega) (by omega)).trans z.start,
      (keep (l.f+4) (by omega) (by omega)).trans z.endEq,
      (keep (l.f+16) (by omega) (by omega)).trans z.kids,
      (keep (l.f+20) (by omega) (by omega)).trans z.parentEq,
      (keep _ (by decide) (by decide)).trans z.modulus,
      (keep (l.f+48) (by omega) (by omega)).trans z.out,
      (keep (l.f+52) (by omega) (by omega)).trans z.empty,
      (keep (l.f+56) (by omega) (by omega)).trans z.stop,
      (keep (l.kids+48) (by omega) (by omega)).trans z.leftStart,
      (keep (l.kids+52) (by omega) (by omega)).trans z.leftEnd,
      (keep (l.kids+112) (by omega) (by omega)).trans z.rightStart,
      (keep (l.kids+116) (by omega) (by omega)).trans z.rightEnd,?_,?_⟩
    · intro k lt
      have := a.firstList
      obtain ⟨al,lo,hi⟩ := l.left
      have rf := a.node
      unfold TopBatch.Next.Layout.row
      rw [out.unchanged _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega)
        (by omega) (.inr (by omega))]
      exact z.left k lt
    · intro k lt
      have := a.secondList
      obtain ⟨al,lo,hi⟩ := l.right
      have rf := a.node
      unfold TopBatch.Next.Layout.col
      rw [out.unchanged _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega)
        (by omega) (.inr (by omega))]
      exact z.right k lt
  · rw [keep _ (by decide) (by decide),a.limit,start,cap]
  · rw [x.beginEq,small (by omega)]; omega

/-- Execution from the right child's full handler through all the
remaining left draws and both filtering loops. -/
theorem siblings (a : Both h l g i s) (hash : Hash) :
    ∃ t b, RingRows.Run hash s t b ∧ b ≤ 3*9667-l.r ∧ Ready h t := by
  obtain ⟨u,_,_,_,pre,out,left⟩ := right_child a.toRightChild hash
  obtain ⟨t,_,tail,bound,done⟩ := to_root left.pc (a.active out) hash
  have := a.capacity
  have := a.rightCapacity
  have := out.count
  have := a.fits
  exact ⟨t,_,pre.trans tail,by omega,done⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
