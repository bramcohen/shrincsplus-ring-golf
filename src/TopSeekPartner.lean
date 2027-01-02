import TopSeekDispatch

/-! The HT3 partner scan walks slots in ascending order. A match saves
the next cursor, then orders the pointers by the low bit of STEP.
Exhaustion advances STEP and clears CUR in the same doubleword. -/

namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {im : Image} {base : Word} {s t u : MachineState}

def label (s : MachineState) (p : Word) := word s p 24

structure Cursor (s t : MachineState) : Prop extends Kept s t where
  frame : t.getReg .x4 = s.getReg .x4
  step : t.getReg .x13 = s.getReg .x13
  side : t.getReg .x14 = s.getReg .x14
  draw : t.getReg .x20 = s.getReg .x20
  key : t.getReg .x21 = s.getReg .x21
  limit : t.getReg .x22 = s.getReg .x22

theorem Cursor.trans (a : Cursor s t) (b : Cursor t u) : Cursor s u :=
  ⟨a.toKept.trans b.toKept, b.frame.trans a.frame, b.step.trans a.step, b.side.trans a.side,
    b.draw.trans a.draw, b.key.trans a.key, b.limit.trans a.limit⟩

theorem Shared.scan (c : Shared im base) (pc : s.pc = loc base 38)
    (valid : Span (s.getReg .x20) 32) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = loc base 39 ∧ Kept s t ∧
      t.getReg .x4 = s.getReg .x4 ∧ t.getReg .x13 = s.getReg .x13 ∧
      t.getReg .x14 = s.getReg .x14 ∧ t.getReg .x16 = s.getReg .x16 ∧
      t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = label s (s.getReg .x20) ∧
      t.getReg .x22 = s.getReg .x22 := by
  have run := c.segment drawLabel rfl (by decide) rfl pc (by
    simp only [Result.obligs, drawLabel.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨valid.1, valid.load 24 (by decide) (by decide)⟩)
  exact ⟨_, run, dest (x := 0x1004) rfl (by decide), kept rfl rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem scan (c : CodeAt im base code) (pc : s.pc = loc base 38)
    (valid : Span (s.getReg .x20) 32) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = loc base 39 ∧ Kept s t ∧
      t.getReg .x4 = s.getReg .x4 ∧ t.getReg .x13 = s.getReg .x13 ∧
      t.getReg .x14 = s.getReg .x14 ∧ t.getReg .x16 = s.getReg .x16 ∧
      t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = label s (s.getReg .x20) ∧
      t.getReg .x22 = s.getReg .x22 :=
  Shared.scan (Or.inl c) pc valid

def past (s : MachineState) := !(s.getReg .x16).ult (s.getReg .x22)

private theorem tested (base : Word) (s : MachineState) :
    (out base 39 exhausted.res s).pc = loc base (if past s then 51 else 40) :=
  branch 0x1030 0x1004 rfl (by decide) (by decide)

theorem Shared.exhaust (c : Shared im base) (pc : s.pc = loc base 39)
    (stop : past s = true) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = loc base 51 ∧ Cursor s t := by
  have run := c.segment exhausted rfl (by decide) rfl pc trivial
  have next := tested base s
  rw [if_pos stop] at next
  exact ⟨_, run, next, kept rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem exhaust (c : CodeAt im base code) (pc : s.pc = loc base 39)
    (stop : past s = true) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = loc base 51 ∧ Cursor s t :=
  Shared.exhaust (Or.inl c) pc stop

theorem Shared.compare (c : Shared im base) (pc : s.pc = loc base 39)
    (more : (s.getReg .x16).ult (s.getReg .x22) = true) (valid : Span (s.getReg .x16) 32) :
    ∃ t, Steps im s 4 4 t ∧
      t.pc = loc base (if s.getReg .x21 != label s (s.getReg .x16) then 39 else 43) ∧
      Cursor s t ∧ t.getReg .x16 = s.getReg .x16 + 32 := by
  have run := c.segment exhausted rfl (by decide) rfl pc trivial
  have next := tested base s
  rw [if_neg (by rw [past, more]; decide)] at next
  have read := c.segment compareLabel rfl (by decide) rfl next (by
    simp only [Result.obligs, compareLabel.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨valid.1, valid.load 24 (by decide) (by decide)⟩)
  have keep : Kept s (out base 39 exhausted.res s) := kept rfl rfl
  exact ⟨_, run.trans read, branch 0xffc 0x100c rfl (by decide) (by decide),
    ⟨keep.trans (kept rfl rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem compare (c : CodeAt im base code) (pc : s.pc = loc base 39)
    (more : (s.getReg .x16).ult (s.getReg .x22) = true) (valid : Span (s.getReg .x16) 32) :
    ∃ t, Steps im s 4 4 t ∧
      t.pc = loc base (if s.getReg .x21 != label s (s.getReg .x16) then 39 else 43) ∧
      Cursor s t ∧ t.getReg .x16 = s.getReg .x16 + 32 :=
  Shared.compare (Or.inl c) pc more valid

def stateAddr (s : MachineState) := s.getReg .x4 + 24

structure Write (s t : MachineState) (w : Word) : Prop where
  regs : RegsPreserved scratch s t
  frame : t.getReg .x4 = s.getReg .x4
  stored : t.getMem (stateAddr s) = w
  keep : ∀ a, a ≠ stateAddr s → t.getMem a = s.getMem a

def incWord (s : MachineState) :=
  replaceWord32 (replaceWord32 (s.getMem (stateAddr s)) 0 ((s.getReg .x13 + 1).truncate 32)) 1 0

theorem Shared.advance (c : Shared im base) (pc : s.pc = loc base 51)
    (valid : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = base ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  have run := c.segment increment rfl (by decide) rfl pc (by
    simp only [Result.obligs, increment.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨valid.load 28 (by decide) (by decide), valid.1, valid.load 24 (by decide) (by decide)⟩)
  have back : (out base 51 increment.res s).pc = loc base 0 := dest (x := 0xf34) rfl (by decide)
  rw [loc, Nat.mul_zero, BitVec.add_zero] at back
  have mem (a : Word) : (out base 51 increment.res s).getMem a =
      if a = stateAddr s then incWord s else s.getMem a := rfl
  refine ⟨_, run, back, ⟨SymState.regsPreserved (st := increment.res.st) (by decide) s _,
    rfl, ?_, ?_⟩, rfl⟩
  · rw [mem, if_pos rfl]
  · intro a ne; rw [mem, if_neg ne]

theorem advance (c : CodeAt im base code) (pc : s.pc = loc base 51)
    (valid : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = base ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 :=
  Shared.advance (Or.inl c) pc valid

def savedWord (s : MachineState) :=
  replaceWord32 (s.getMem (stateAddr s)) 1 ((s.getReg .x16).truncate 32)

/-- Order the just-compared slots and save the already incremented
cursor before jumping to matched. -/
theorem matched (c : CodeAt im base code) (pc : s.pc = loc base 43)
    (valid : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = loc base 99 ∧ Write s t (savedWord s) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then s.getReg .x16 - 32 else s.getReg .x20) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else s.getReg .x16 - 32) := by
  let a := out base 43 putCursor.res s
  have run : Steps im s 2 2 a := segment c putCursor rfl (by decide) pc (by
    simp only [Result.obligs, putCursor.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨valid.1, valid.load 28 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if s.getReg .x14 != 0 then 48 else 45) :=
    branch 0x1014 0x1008 rfl (by decide) (by decide)
  have mem (p : Word) : a.getMem p =
      if p = stateAddr s then savedWord s else s.getMem p := rfl
  have front : RegsPreserved scratch s a :=
    SymState.regsPreserved (st := putCursor.res.st) (by decide) s _
  have minus : s.getReg .x16 + 18446744073709551584#64 = s.getReg .x16 - 32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  by_cases side : (s.getReg .x14 != 0) = true
  · rw [if_pos side] at ap
    rw [if_pos side, if_pos side]
    have right := segment c rightDraw rfl (by decide) ap trivial
    have keep : Kept a (out base 48 rightDraw.res a) := kept rfl rfl
    refine ⟨_, run.trans right, dest (x := 0x10cc) rfl (by decide),
      ⟨front.trans keep.regs (fun _ h => h) (fun _ h => h), rfl,
       (mem _).trans (if_pos rfl), fun p h => (mem p).trans (if_neg h)⟩, minus, rfl⟩
  · rw [if_neg side] at ap
    rw [if_neg side, if_neg side]
    have left := segment c leftDraw rfl (by decide) ap trivial
    have keep : Kept a (out base 45 leftDraw.res a) := kept rfl rfl
    refine ⟨_, run.trans left, dest (x := 0x10d8) rfl (by decide),
      ⟨front.trans keep.regs (fun _ h => h) (fun _ h => h), rfl,
       (mem _).trans (if_pos rfl), fun p h => (mem p).trans (if_neg h)⟩, rfl, minus⟩

/-- Address of the i-th partner starting at the incoming cursor. -/
def slot (s : MachineState) (i : Nat) := s.getReg .x16 + BitVec.ofNat 64 (32*i)

def Present (s : MachineState) (i : Nat) :=
  (slot s i).ult (s.getReg .x22) = true ∧ Span (slot s i) 32

def Skipped (s : MachineState) (n : Nat) :=
  ∀ i < n, Present s i ∧ s.getReg .x21 ≠ label s (slot s i)

private theorem Cursor.write {w : Word} (a : Cursor s t) (b : Write t u w) :
    Write s u w := by
  have addr : stateAddr t = stateAddr s := congrArg (· + 24) a.frame
  refine ⟨a.regs.trans b.regs (fun _ h => h) (fun _ h => h), b.frame.trans a.frame,
    addr ▸ b.stored, ?_⟩
  intro p h
  rw [b.keep _ (by rw [addr]; exact h), MachineState.getMem, a.mem]
  rfl

theorem Shared.skip (c : Shared im base) (pc : s.pc = loc base 39) {n : Nat} (no : Skipped s n) :
    ∃ t, Steps im s (4*n) (4*n) t ∧ t.pc = loc base 39 ∧ Cursor s t ∧
      t.getReg .x16 = slot s n := by
  induction n with
  | zero =>
    refine ⟨s, .refl _, pc, ⟨⟨.refl _ _, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [slot, Nat.mul_zero, BitVec.add_zero]
  | succ n ih =>
    obtain ⟨u, st, here, a, pos⟩ := ih (fun i hi => no i (by omega))
    obtain ⟨⟨more, valid⟩, diff⟩ := no n (by omega)
    obtain ⟨t, run, next, b, inc⟩ := c.compare here (by rw [pos, a.limit]; exact more)
      (by rw [pos]; exact valid)
    have miss : u.getReg .x21 ≠ label u (u.getReg .x16) := by
      rw [pos, a.key, label, word, MachineState.getMem, a.mem]
      exact diff
    rw [if_pos (bne_iff_ne.mpr miss)] at next
    rw [Nat.mul_succ]
    refine ⟨t, st.trans run, next, a.trans b, ?_⟩
    rw [inc, pos, slot, slot, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

theorem skip (c : CodeAt im base code) (pc : s.pc = loc base 39) {n : Nat} (no : Skipped s n) :
    ∃ t, Steps im s (4*n) (4*n) t ∧ t.pc = loc base 39 ∧ Cursor s t ∧
      t.getReg .x16 = slot s n :=
  Shared.skip (Or.inl c) pc no

/-- Both layouts save the cursor and order the pair in five instructions.
Only the PC at matched depends on the length of the tip routine. -/
def Matched (im : Image) (base : Word) (j : Nat) : Prop :=
  ∀ {s : MachineState}, s.pc = loc base 43 → Span (s.getReg .x4) 64 →
    ∃ t, Steps im s 5 5 t ∧ t.pc = loc base j ∧ Write s t (savedWord s) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then s.getReg .x16 - 32 else s.getReg .x20) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else s.getReg .x16 - 32)

/-- A match after exactly n unequal labels takes 4*n+9 cycles from
the partner test. Only the cursor half of the state word is replaced. -/
theorem Shared.found (c : Shared im base)
    {j : Nat} (choosePair : Matched im base j) (pc : s.pc = loc base 39)
    (valid : Span (s.getReg .x4) 64) {n : Nat} (no : Skipped s n)
    (present : Present s n) (eq : s.getReg .x21 = label s (slot s n)) :
    ∃ t, Steps im s (4*n+9) (4*n+9) t ∧ t.pc = loc base j ∧
      Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s n + 32).truncate 32)) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then slot s n else s.getReg .x20) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s n) := by
  obtain ⟨u, run, here, a, pos⟩ := c.skip pc no
  obtain ⟨v, test, next, b, inc⟩ := c.compare here (by rw [pos, a.limit]; exact present.1)
    (by rw [pos]; exact present.2)
  have hit : u.getReg .x21 = label u (u.getReg .x16) := by
    rw [pos, a.key, label, word, MachineState.getMem, a.mem]
    exact eq
  rw [if_neg (by rw [hit]; simp)] at next
  have both := a.trans b
  obtain ⟨t, choose, destPC, write, left, right⟩ := choosePair next (by rw [both.frame]; exact valid)
  rw [pos] at inc
  rw [both.side, both.draw, inc, BitVec.add_sub_cancel] at left right
  have stored := both.write write
  rw [savedWord, stateAddr, both.frame, inc, MachineState.getMem, both.mem] at stored
  exact ⟨t, (run.trans test).trans choose, destPC, stored, left, right⟩

theorem found (c : CodeAt im base code) (pc : s.pc = loc base 39)
    (valid : Span (s.getReg .x4) 64) {n : Nat} (no : Skipped s n)
    (present : Present s n) (eq : s.getReg .x21 = label s (slot s n)) :
    ∃ t, Steps im s (4*n+9) (4*n+9) t ∧ t.pc = loc base 99 ∧
      Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s n + 32).truncate 32)) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then slot s n else s.getReg .x20) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s n) :=
  Shared.found (Or.inl c) (j := 99) (fun {s} hp span => matched (s := s) c hp span) pc valid no present eq

/-- Exhausting the partners takes 4*n+5 cycles including the advance
and the jump back to seek. It never reads the first excluded slot. -/
theorem Shared.exhausted_range (c : Shared im base) (pc : s.pc = loc base 39)
    (valid : Span (s.getReg .x4) 64) {n : Nat} (no : Skipped s n)
    (endOfRow : (slot s n).ult (s.getReg .x22) = false) :
    ∃ t, Steps im s (4*n+5) (4*n+5) t ∧ t.pc = base ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  obtain ⟨u, run, here, a, pos⟩ := c.skip pc no
  obtain ⟨v, test, next, b⟩ := c.exhaust here (by rw [past, pos, a.limit, endOfRow]; rfl)
  have both := a.trans b
  obtain ⟨t, step, destPC, write, inc⟩ := c.advance next (by rw [both.frame]; exact valid)
  have stored := both.write write
  rw [incWord, stateAddr, both.frame, both.step, MachineState.getMem, both.mem] at stored
  rw [both.step] at inc
  exact ⟨t, (run.trans test).trans step, destPC, stored, inc⟩

theorem exhausted_range (c : CodeAt im base code) (pc : s.pc = loc base 39)
    (valid : Span (s.getReg .x4) 64) {n : Nat} (no : Skipped s n)
    (endOfRow : (slot s n).ult (s.getReg .x22) = false) :
    ∃ t, Steps im s (4*n+5) (4*n+5) t ∧ t.pc = base ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 :=
  Shared.exhausted_range (Or.inl c) pc valid no endOfRow

/-- For any aligned range of n slots, scanning returns the first match
or advances after all n comparisons. The final slot and the no-match
path share the worst-case cost of 4*n+5 ordinary cycles. -/
theorem Shared.partners (c : Shared im base)
    {j : Nat} (choosePair : Matched im base j) (pc : s.pc = loc base 39)
    (frame : Span (s.getReg .x4) 64) (n : Nat) (space : Span (s.getReg .x16) (32*n))
    (endOfRow : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*n) :
    ∃ t k, Steps im s k k t ∧ k ≤ 4*n+5 ∧
      ((Skipped s n ∧ t.pc = base ∧ Write s t (incWord s)) ∨
       ∃ i < n, Skipped s i ∧ s.getReg .x21 = label s (slot s i) ∧ t.pc = loc base j ∧
         Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s i + 32).truncate 32)) ∧
         t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else s.getReg .x20) ∧
         t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s i)) := by
  obtain ⟨align, bound⟩ := space
  unfold MEMORY_BYTES at bound
  have addr (i : Nat) (hi : i ≤ n) : (slot s i).toNat = (s.getReg .x16).toNat + 32*i := by
    rw [slot, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32*i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have present (i : Nat) (hi : i < n) : Present s i := by
    simp only [Present, BitVec.ult, decide_eq_true_eq, Span, MEMORY_BYTES, addr i hi.le]
    omega
  by_cases someHit : ∃ i < n, s.getReg .x21 = label s (slot s i)
  · let i := Nat.find someHit
    obtain ⟨hi, hit⟩ := Nat.find_spec someHit
    have prev : Skipped s i := fun j hj =>
      ⟨present j (lt_trans hj hi), fun eq => Nat.find_min someHit hj ⟨lt_trans hj hi,eq⟩⟩
    obtain ⟨t, run, here, write, left, right⟩ := c.found choosePair pc frame prev (present i hi) hit
    exact ⟨t, _, run, by unfold i; omega, .inr ⟨i,hi,prev,hit,here,write,left,right⟩⟩
  · have prev : Skipped s n := fun j hj => ⟨present j hj, fun eq => someHit ⟨j,hj,eq⟩⟩
    have stop : (slot s n).ult (s.getReg .x22) = false := by
      simp [BitVec.ult, addr n le_rfl, endOfRow]
    obtain ⟨t, run, here, write, _⟩ := c.exhausted_range pc frame prev stop
    exact ⟨t, _, run, le_rfl, .inl ⟨prev,here,write⟩⟩

theorem partners (c : CodeAt im base code) (pc : s.pc = loc base 39)
    (frame : Span (s.getReg .x4) 64) (n : Nat) (space : Span (s.getReg .x16) (32*n))
    (endOfRow : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*n) :
    ∃ t k, Steps im s k k t ∧ k ≤ 4*n+5 ∧
      ((Skipped s n ∧ t.pc = base ∧ Write s t (incWord s)) ∨
       ∃ i < n, Skipped s i ∧ s.getReg .x21 = label s (slot s i) ∧ t.pc = loc base 99 ∧
         Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s i + 32).truncate 32)) ∧
         t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else s.getReg .x20) ∧
         t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s i)) :=
  Shared.partners (Or.inl c) (j := 99) (fun {s} hp span => matched (s := s) c hp span) pc frame n space endOfRow

end Alias29.U2752.TopSeek
