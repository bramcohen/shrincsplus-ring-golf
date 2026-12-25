import RingLookupSpills

/-! Search a materialized list of pairs of 64-bit labels in order.
x10 points at the current row and x11 counts the rows left. On return,
x10 points at the first equal pair, or one past the list on exhaustion.
The table is read-only. No flag indicating that a pair exists is input. -/

namespace Alias29.Images.Ring.Exit.Lookup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv AttemptFrame
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

def loopWords : Words :=
  [0x02058063,               -- BEQ x11, x0, +32
   0x00053283, 0x00853303,   -- LD x5 and x6 from x10
   0x00628863,               -- BEQ x5, x6, +16
   0x01050513, 0xfff58593,   -- advance x10 and decrement x11
   0xfe9ff06f,               -- JAL x0, -24
   0x00100813]               -- set x16 to one

def scanWords : Words := 0x00000813 :: loopWords -- first clear x16

variable {im : Image} {pc : Word} {s : MachineState} {p n : Nat} {l r : Word}

structure Cursor (pc : Word) (p n : Nat) (s : MachineState) : Prop where
  pos : s.pc = pc
  ptr : s.getReg .x10 = BitVec.ofNat 64 p
  count : s.getReg .x11 = BitVec.ofNat 64 n
  clear : s.getReg .x16 = 0

private theorem valid (aligned : p % 8 = 0) (room : p + 16 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 p + signExtend12 0) 8 = true ∧
    accessValid (BitVec.ofNat 64 p + signExtend12 8) 8 = true := by
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq,
    BitVec.toNat_add, BitVec.toNat_ofNat, show (signExtend12 0).toNat = 0 from rfl,
    show (signExtend12 8).toNat = 8 from rfl, MEMORY_BYTES] at *
  omega

def pair (s : MachineState) (l r : Word) :=
  ((s.setReg .x5 l).setReg .x6 r).setPC (s.pc + 12)

theorem read (code : CodeAt im pc loopWords) (cur : Cursor pc p (n+1) s)
    (aligned : p % 8 = 0) (room : p + 16*(n+1) ≤ MEMORY_BYTES)
    (left : s.getMem (BitVec.ofNat 64 p) = l)
    (right : s.getMem (BitVec.ofNat 64 (p+8)) = r) :
    Steps im s 3 3 (pair s l r) := by
  let t := s.setPC (pc+4)
  let u := (t.setReg .x5 l).setPC (pc+8)
  have go : ordinaryStep s (.base (.BEQ .x11 .x0 32)) = some t := by
    have nz : s.getReg .x11 ≠ 0#64 := by
      intro eq
      have e := congrArg BitVec.toNat (cur.count.symm.trans eq)
      rw [BitVec.toNat_ofNat, show (0#64).toNat = 0 from rfl] at e
      unfold MEMORY_BYTES at room
      omega
    change some (execInstrBr s (.BEQ .x11 .x0 32)) = _
    rw [execInstrBr, cur.pos, show s.getReg .x0 = 0#64 from rfl]
    simp [nz, t]
  obtain ⟨a, b⟩ := valid aligned (by omega)
  have readL : ordinaryStep t (.base (.LD .x5 .x10 0)) = some u := by
    have ok : memoryArgumentsValid t (.LD .x5 .x10 0) = true := by
      change accessValid (s.getReg .x10 + signExtend12 0) 8 = true
      rw [cur.ptr, a]
    change (if memoryArgumentsValid t (.LD .x5 .x10 0) then
      some (execInstrBr t (.LD .x5 .x10 0)) else none) = _
    rw [if_pos ok, execInstrBr]
    change some ((t.setReg .x5 (s.getMem (s.getReg .x10 + 0#64))).setPC (pc+4+4)) = _
    rw [cur.ptr, BitVec.add_zero, left, BitVec.add_assoc]
    rfl
  have readR : ordinaryStep u (.base (.LD .x6 .x10 8)) = some (pair s l r) := by
    have ok : memoryArgumentsValid u (.LD .x6 .x10 8) = true := by
      change accessValid (s.getReg .x10 + signExtend12 8) 8 = true
      rw [cur.ptr, b]
    change (if memoryArgumentsValid u (.LD .x6 .x10 8) then
      some (execInstrBr u (.LD .x6 .x10 8)) else none) = _
    rw [if_pos ok, execInstrBr]
    change some ((u.setReg .x6 (s.getMem (s.getReg .x10 + BitVec.ofNat 64 8))).setPC
      (pc+8+4)) = _
    rw [cur.ptr, ← BitVec.ofNat_add, right, BitVec.add_assoc, pair, cur.pos]
    rfl
  exact .step ((CodeAt.fetch code s cur.pos).trans rfl) go
    (.step ((CodeAt.fetch_at code 1 0x00053283 rfl t rfl).trans rfl) readL
      (.step ((CodeAt.fetch_at code 2 0x00853303 rfl u rfl).trans rfl) readR (.refl _)))

theorem found (code : CodeAt im pc loopWords) (pos : s.pc = pc) (eq : l = r) :
    ∃ t, Steps im (pair s l r) 2 2 t ∧ t.pc = pc+32 ∧ t.mem = s.mem ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x10 = s.getReg .x10 ∧
      t.getReg .x16 = 1 := by
  let v := (pair s l r).setPC (pc+28)
  have here : (pair s l r).pc = pc+12 := congrArg (· + 12) pos
  have hit : ordinaryStep (pair s l r) (.base (.BEQ .x5 .x6 16)) = some v := by
    change some (execInstrBr (pair s l r) (.BEQ .x5 .x6 16)) = _
    rw [execInstrBr, here, show (pair s l r).getReg .x5 = l from rfl,
      show (pair s l r).getReg .x6 = r from rfl, if_pos (by simpa using eq),
      BitVec.add_assoc]
    rfl
  let t := execInstrBr v (.ADDI .x16 .x0 1)
  have run : Steps im (pair s l r) 2 2 t :=
    .step ((CodeAt.fetch_at code 3 0x00628863 rfl _ here).trans rfl) hit
      (.step ((CodeAt.fetch_at code 7 0x00100813 rfl v rfl).trans rfl) rfl (.refl _))
  exact ⟨t, run, by change pc+28+4 = _; rw [BitVec.add_assoc]; rfl, rfl, rfl, rfl, rfl⟩

theorem advance (code : CodeAt im pc loopWords) (cur : Cursor pc p (n+1) s) (ne : l ≠ r) :
    ∃ t, Steps im (pair s l r) 4 4 t ∧ Cursor pc (p+16) n t ∧
      t.mem = s.mem ∧ t.getReg .x2 = s.getReg .x2 := by
  let u := (pair s l r).setPC (pc+16)
  let v := execInstrBr u (.ADDI .x10 .x10 16)
  let w := execInstrBr v (.ADDI .x11 .x11 4095)
  let t := execInstrBr w (.JAL .x0 2097128)
  have here : (pair s l r).pc = pc+12 := congrArg (· + 12) cur.pos
  have miss : ordinaryStep (pair s l r) (.base (.BEQ .x5 .x6 16)) = some u := by
    change some (execInstrBr (pair s l r) (.BEQ .x5 .x6 16)) = _
    rw [execInstrBr, here, show (pair s l r).getReg .x5 = l from rfl,
      show (pair s l r).getReg .x6 = r from rfl, if_neg (by simpa using ne), BitVec.add_assoc]
    rfl
  have vpc : v.pc = pc+20 := by change pc+16+4 = _; rw [BitVec.add_assoc]; rfl
  have wpc : w.pc = pc+24 := by change v.pc+4 = _; rw [vpc, BitVec.add_assoc]; rfl
  have run : Steps im (pair s l r) 4 4 t :=
    .step ((CodeAt.fetch_at code 3 0x00628863 rfl _ here).trans rfl) miss
      (.step ((CodeAt.fetch_at code 4 0x01050513 rfl u rfl).trans rfl) rfl
        (.step ((CodeAt.fetch_at code 5 0xfff58593 rfl v vpc).trans rfl) rfl
          (.step ((CodeAt.fetch_at code 6 0xfe9ff06f rfl w wpc).trans rfl) rfl (.refl _))))
  refine ⟨t, run, ⟨?_, ?_, ?_, cur.clear⟩, rfl, rfl⟩
  · change w.pc + signExtend21 2097128 = _
    rw [wpc, BitVec.add_assoc, show 24 + signExtend21 2097128 = 0#64 from rfl, BitVec.add_zero]
  · change s.getReg .x10 + signExtend12 16 = _
    rw [cur.ptr, BitVec.ofNat_add]
    rfl
  · change s.getReg .x11 + signExtend12 4095 = _
    rw [cur.count, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + signExtend12 4095 = 0#64 from rfl, BitVec.add_zero]

theorem empty (code : CodeAt im pc loopWords) (cur : Cursor pc p 0 s) :
    Steps im s 1 1 (s.setPC (pc+32)) := by
  have op : ordinaryStep s (.base (.BEQ .x11 .x0 32)) = some (s.setPC (pc+32)) := by
    change some (execInstrBr s (.BEQ .x11 .x0 32)) = _
    rw [execInstrBr, cur.pos, cur.count]
    rfl
  exact .step ((CodeAt.fetch code s cur.pos).trans rfl) op (.refl _)

#print axioms read
#print axioms found
#print axioms advance
#print axioms empty
end Alias29.Images.Ring.Exit.Lookup
