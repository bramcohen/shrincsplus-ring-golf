import TopBatchCombined2752

/-! Static layout and live output invariant for the HT3 right_out loop.
The next output word follows a possibly nonempty list. Its elements
can refer to any record in the current allocation before OUT. -/

namespace Alias29.U2752.TopBatch.Next
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

structure Layout where
  f : Nat
  a : Nat
  r : Nat
  d : Nat
  cap : Nat
  kids : Nat
  l : Nat
  m : Nat
  q : Nat
  n : Nat
  frame : 64 ≤ f ∧ f%4 = 0 ∧ f+64 ≤ kids
  children : kids%4 = 0 ∧ kids+128 ≤ a
  slots : a%4 = 0 ∧ a+32*r ≤ d
  array : d%4 = 0 ∧ d+4*cap ≤ 2^24
  left : l%4 = 0 ∧ d+4*cap ≤ l ∧ l+4*m ≤ 2^24
  right : q%4 = 0 ∧ d+4*cap ≤ q ∧ q+4*n ≤ 2^24

def Layout.row (g : Layout) (i : Nat) := g.l+4*i
def Layout.col (g : Layout) (j : Nat) := g.q+4*j
def Layout.pos (g : Layout) (xs : Items) := g.d + 4*xs.length

/-- A list of record pointers with their original TWIN flags. -/
def Entries (g : Layout) (s : MachineState) : Nat → Items → Prop
  | _, [] => True
  | p, (x,flag)::xs =>
      read s p = x ∧ g.a ≤ x ∧ Valid (x+28) ∧ x+32 ≤ g.d ∧
      read s (x+28) = flag ∧ Entries g s (p+4) xs

variable {g : Layout} {s t : MachineState} {i j p : Nat} {xs : Items}

theorem Entries.listed (h : Entries g s p xs) : Listed s g.d p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons item xs ih =>
    obtain ⟨x,flag⟩ := item
    obtain ⟨load,_,ok,lo,test,rest⟩ := h
    exact ⟨load,ok,lo,test,ih rest⟩

theorem Entries.move (h : Entries g s p xs) (e : t.mem = s.mem) : Entries g t p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons item xs ih =>
    obtain ⟨x,flag⟩ := item
    obtain ⟨load,a,ok,lo,test,rest⟩ := h
    exact ⟨(read_congr e _).trans load,a,ok,lo,(read_congr e _).trans test,ih rest⟩

theorem Entries.append (h : Entries g s p xs) (x : Nat) (valid : Valid (x+28))
    (lo : g.a ≤ x) (hi : x+32 ≤ g.d)
    (start : g.d ≤ p) (al : p%4 = 0) (room : p+4*xs.length+4 ≤ 2^24)
    (store : read t (p+4*xs.length) = x)
    (keep : ∀ z, Valid z → g.a ≤ z → z < p+4*xs.length → read t z = read s z) :
    Entries g t p (xs ++ [(x,read s (x+28))]) := by
  induction xs generalizing p with
  | nil => exact ⟨store,lo,valid,hi,keep _ valid (by omega) (by simp; omega),trivial⟩
  | cons item xs ih =>
    obtain ⟨y,flag⟩ := item
    obtain ⟨load,a,ok,le,test,rest⟩ := h
    rw [List.length_cons] at room store keep
    have pos : p+4*xs.length.succ = p+4+4*xs.length := by omega
    rw [pos] at store
    exact ⟨(keep p ⟨al,by omega⟩ (by omega) (by omega)).trans load,a,ok,le,
      (keep _ ok (by omega) (by omega)).trans test,
      ih rest (by omega) (by omega) (by omega) store (fun z v l h => keep z v l (by omega))⟩

structure Data (g : Layout) (s : MachineState) : Prop where
  start : read s g.f = g.a
  complete : read s (g.f+44) = g.a+32*g.r
  out : read s (g.f+48) = g.d
  stop : read s (g.f+56) = g.d+4*g.cap
  rightStart : read s (g.kids+112) = g.q
  rightEnd : read s (g.kids+116) = g.col g.n
  left : ∀ i < g.m, TopCombine.span (w (read s (g.row i))) 32
  right : ∀ j < g.n, TopCombine.span (w (read s (g.col j))) 32

theorem Data.move (h : Data g s)
    (keep : ∀ z, Valid z → z ≠ g.f+52 →
      (z < g.d ∨ g.d+4*g.cap ≤ z) → read t z = read s z) : Data g t := by
  obtain ⟨_,af,fk⟩ := g.frame
  obtain ⟨ak,ka⟩ := g.children
  have ad := g.slots.2
  have max := g.array.2
  constructor
  · rw [keep _ ⟨af,by omega⟩ (by omega) (by omega),h.start]
  · rw [keep _ ⟨by omega,by omega⟩ (by omega) (by omega),h.complete]
  · rw [keep _ ⟨by omega,by omega⟩ (by omega) (by omega),h.out]
  · rw [keep _ ⟨by omega,by omega⟩ (by omega) (by omega),h.stop]
  · rw [keep _ ⟨by omega,by omega⟩ (by omega) (by omega),h.rightStart]
  · rw [keep _ ⟨by omega,by omega⟩ (by omega) (by omega),h.rightEnd]
  · intro i hi
    obtain ⟨al,lo,hi'⟩ := g.left
    unfold Layout.row
    rw [keep _ ⟨by omega,by omega⟩ (by omega) (by omega)]
    exact h.left i hi
  · intro j hj
    obtain ⟨al,lo,hi'⟩ := g.right
    unfold Layout.col
    rw [keep _ ⟨by omega,by omega⟩ (by omega) (by omega)]
    exact h.right j hj

structure Control (g : Layout) (s : MachineState) : Prop where
  frame : s.getReg .x4 = w g.f
  ne : s.getReg .x4 ≠ s.getReg .x6
  mode : s.getReg .x7 = 2
  kids : s.getReg .x28 = w g.kids
  limit : s.getReg .x30 = w (g.row g.m)

def clob : List Reg := [.x8,.x9,.x13,.x17,.x18,.x29,.x31]

theorem Control.move (h : Control g s) (k : RegsPreserved clob s t) : Control g t :=
  ⟨(k _ (by decide)).trans h.frame, by rw [k .x4 (by decide),k .x6 (by decide)]; exact h.ne,
   (k _ (by decide)).trans h.mode, (k _ (by decide)).trans h.kids, (k _ (by decide)).trans h.limit⟩

structure Ready (g : Layout) (s : MachineState) (xs : Items) : Prop where
  ctl : Control g s
  data : Data g s
  used : read s (g.f+52) = g.pos xs
  output : Entries g s g.d xs
  size : xs.length ≤ g.cap

theorem Ready.move (h : Ready g s xs) (k : RegsPreserved clob s t) (e : t.mem = s.mem) :
    Ready g t xs :=
  ⟨h.ctl.move k, h.data.move (fun z _ _ _ => read_congr e z), (read_congr e _).trans h.used,
   h.output.move e, h.size⟩

structure Cursor (g : Layout) (s : MachineState) (xs : Items) (i j : Nat) : Prop where
  ready : Ready g s xs
  room : xs.length < g.cap
  row : i < g.m
  col : j ≤ g.n
  left : s.getReg .x29 = w (g.row i)
  right : s.getReg .x31 = w (g.col j)

end Alias29.U2752.TopBatch.Next
