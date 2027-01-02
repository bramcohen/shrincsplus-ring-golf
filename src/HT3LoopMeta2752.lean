import HT3MatchedOutput2752
import HT3MatchedNext2752

/-! Metadata for repeated HT3 insertion. COMPLETE is fixed, END grows
by one slot per query, and the output cursor grows on any label hit. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid w small)
open TopBatch.Next (Data Cursor)
open Uniform2752.JoinLabel
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

abbrev Layout := TopBatch.Next.Layout

/-- The parent precedes the active frame. The record allocation
can hold the complete list plus one new record per output slot. -/
structure Bounds (g : Layout) (p m : Nat) : Prop where
  parent : 0x2060 ≤ p ∧ p%8 = 0 ∧ p+64 ≤ g.f
  aligned : g.f%8 = 0 ∧ g.a%8 = 0
  space : g.a+32*(g.r+g.cap) ≤ g.d
  fit : Fits m

/-- Only the packet, END, USED, records and output pointers can change. -/
def Keep (g : Layout) (s t : MachineState) : Prop :=
  ∀ z, Valid z → (z+4 ≤ 0x2000 ∨ 0x2060 ≤ z) → z ≠ g.f+4 → z ≠ g.f+52 →
    (z < g.a ∨ g.d+4*g.cap ≤ z) → read t z = read s z

structure Fields (g : Layout) (p m n : Nat) (s : MachineState) : Prop where
  ports : TopHash.Ports s
  parent : read s (g.f+20) = p
  modulus : read s (p+12) = m
  endEq : read s (g.f+4) = g.a+32*n
  left : ∀ i < g.m, TopHash.Span (w (read s (g.row i))) 16
  right : ∀ j < g.n, TopHash.Span (w (read s (g.col j))) 16

structure Live (g : Layout) (p m n : Nat) (s : MachineState) (xs : Items) (i j : Nat) : Prop where
  cur : Cursor g s xs i j
  fields : Fields g p m n s
  limit : n ≤ g.r+xs.length

variable {im : Image} {b : Word} {s t u : MachineState} {g : Layout}
variable {p m n i j : Nat} {xs ys : Items}

theorem Keep.trans (a : Keep g s t) (b : Keep g t u) : Keep g s u :=
  fun z v pkt e d away => (b z v pkt e d away).trans (a z v pkt e d away)

theorem ordinary (h : TopBatch.Next.Frame g s t) : Keep g s t := by
  intro z v _ _ ne away
  have := g.slots.2
  exact h z v ne (by omega)

def scratch : List Reg := TopBatch.Next.clob ++ Matched.changed
def changed : List Reg := scratch ++ [.x4,.x7,.x14,.x15]

theorem Fields.move (a : Fields g p m n s) (h : Bounds g p m)
    (regs : RegsPreserved scratch s t) (frame : Keep g s t) {n' : Nat}
    (stop : read t (g.f+4) = g.a+32*n') : Fields g p m n' t := by
  obtain ⟨lo,al,before⟩ := h.parent
  obtain ⟨_,af,sep⟩ := g.frame
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  have ports := a.ports
  refine ⟨⟨(regs _ (by decide)).trans ports.mode,(regs _ (by decide)).trans ports.src,
    (regs _ (by decide)).trans ports.bytes,(regs _ (by decide)).trans ports.dst,
    (regs _ (by decide)).trans ports.radix⟩,?_,?_,stop,?_,?_⟩
  · rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega),a.parent]
  · rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega),a.modulus]
  · intro i lt
    obtain ⟨l,r,up⟩ := g.left
    unfold TopBatch.Next.Layout.row
    rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega)]
    exact a.left i lt
  · intro j lt
    obtain ⟨l,r,up⟩ := g.right
    unfold TopBatch.Next.Layout.col
    rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega)]
    exact a.right j lt

theorem Fields.walk (a : Fields g p m n s) (h : Bounds g p m)
    (regs : RegsPreserved TopBatch.Next.clob s t) (frame : TopBatch.Next.Frame g s t) :
    Fields g p m n t := by
  have := g.frame.2.1
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  exact a.move h (fun q ne => regs q (fun e => ne
    ((by decide : ∀ r ∈ TopBatch.Next.clob, r ∈ scratch) _ e))) (ordinary frame)
    ((frame _ ⟨by omega,by omega⟩ (by omega) (by omega)).trans a.endEq)

theorem copyData (a : Data g s) (h : Bounds g p m) (frame : Keep g s t) : Data g t := by
  obtain ⟨lo,_,before⟩ := h.parent
  obtain ⟨_,af,fk⟩ := g.frame
  obtain ⟨ak,ka⟩ := g.children
  have := g.slots.2
  have := g.array.2
  constructor
  · rw [frame _ ⟨af,by omega⟩ (by omega) (by omega) (by omega) (by omega),a.start]
  · rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega),a.complete]
  · rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega),a.out]
  · rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega),a.stop]
  · rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega),a.rightStart]
  · rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega),a.rightEnd]
  · intro i lt
    obtain ⟨l,r,up⟩ := g.left
    unfold TopBatch.Next.Layout.row
    rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega)]
    exact a.left i lt
  · intro j lt
    obtain ⟨l,r,up⟩ := g.right
    unfold TopBatch.Next.Layout.col
    rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega)]
    exact a.right j lt

theorem field (s : MachineState) (x : Nat) (al : x%8=0) (upper : x ≤ 2^24) (off : Nat) :
    TopSeek.word s (w x) off = w (read s (x+off)) := by
  rw [TopSeek.word_eq_getWord32 (by rw [small upper]; exact al),
    show w x + BitVec.ofNat 64 off = w (x+off) from bv_ofNat_add _ _]
  exact TopBatch.word_read s (x+off)

theorem startRead (s : MachineState) (x : Nat) (al : x%8=0) (upper : x ≤ 2^24)
    (reg : s.getReg .x4 = w x) : TopHash.start s = w (read s x) := by
  have eq := field s x al upper 0
  rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 by decide,BitVec.add_zero] at eq
  rw [TopHash.start,reg]; exact eq

theorem endRead (s : MachineState) (x : Nat) (al : x%8=0) (upper : x ≤ 2^24)
    (reg : s.getReg .x4 = w x) : TopHash.slot s = w (read s (x+4)) := by
  have eq := field s x al upper 4
  rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 4) = 0#64 by decide,BitVec.add_zero] at eq
  rw [TopHash.slot,reg]; exact eq

theorem Live.table (a : Live g p m n s xs i j) (h : Bounds g p m) :
    Matched.Table s n m ∧ TopHash.slot s = w (g.a+32*n) ∧ g.a+32*n+32 ≤ g.d := by
  obtain ⟨lo,ap,sep⟩ := h.parent
  obtain ⟨af,aa⟩ := h.aligned
  have := h.space
  have := a.cur.room
  have := a.limit
  have := g.frame.2.2
  have := g.children.2
  have := g.array.2
  have reg := a.cur.ready.ctl.frame
  have pos : TopHash.slot s = w (g.a+32*n) := by
    rw [endRead s _ af (by omega) reg,a.fields.endEq]
  have first : TopHash.start s = w g.a := by
    rw [startRead s _ af (by omega) reg,a.cur.ready.data.start]
  have par : TopHash.parent s = w p := by
    rw [TopHash.parent,reg,← a.fields.parent]
    exact field s _ af (by omega) 20
  have modEq : TopHash.modulus s = divisor m := by
    rw [TopHash.modulus,par,divisor,← a.fields.modulus]
    exact field s _ ap (by omega) 12
  refine ⟨⟨?_,?_,?_,?_,h.fit,modEq⟩,pos,by omega⟩
  · constructor <;> simp only [reg,par,pos,small (by omega : g.f ≤ 2^24),
      small (by omega : p ≤ 2^24),small (by omega : g.a+32*n ≤ 2^24)]
    · constructor <;> rw [small (by omega)] <;> try unfold MEMORY_BYTES
      all_goals omega
    · constructor <;> rw [small (by omega)] <;> try unfold MEMORY_BYTES
      all_goals omega
    · constructor <;> rw [small (by omega)] <;> try unfold MEMORY_BYTES
      all_goals omega
    · omega
    · omega
  · rw [reg,first,small (by omega),small (by omega)]; omega
  · rw [first,small (by omega)]; exact aa
  · rw [first,pos,small (by omega),small (by omega)]

#print axioms Fields.walk
#print axioms copyData
#print axioms Live.table
end Alias29.U2752.HT3.Loop
