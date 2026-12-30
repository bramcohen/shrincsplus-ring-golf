import SignLogHeapSeek2752
import TopSeekPartner
import TopSeekRows

/-!
The seek window rows on the log image (`LogHeap.Seek.Window`, word 38 the call of the shared scan
helper): the resume (18 to 24), the range (24 to 38 or 51), the partner loop from word 39 (skip,
found, exhausted), the advance (51) and `Window.partners`. These are the `TopSeek.Shared` proofs
with the segment equalities checked against `LogHeap.Seek.words`; none of them runs word 38.
No hypotheses beyond each lemma's own.
-/

namespace Alias29.U2752.LogHeap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

open TopSeek
variable {im : Image} {base : Word} {s t u : MachineState}

/-- A newly completed child resumes the parent's draw. The saved parent
address comes from offset 20 of the child's frame. -/
theorem Window.resume (c : Window im base) (pc : s.pc = loc base 18)
    (child : Span (s.getReg .x4) 64) (par : Span (field s 20) 64)
    (sibling : Span (s.getReg .x4 ^^^ 64) 64) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = loc base 24 ∧ Kept s t ∧
      t.getReg .x4 = field s 20 ∧ t.getReg .x9 = s.getReg .x4 ∧
      t.getReg .x8 = s.getReg .x4 ^^^ 64 ∧
      t.getReg .x13 = word s (field s 20) 24 ∧
      t.getReg .x14 = side (word s (field s 20) 24) ∧
      t.getReg .x16 = first s (s.getReg .x4 ^^^ 64) := by
  have run := c.segment parent rfl (by decide) (by intro l; cases l <;> rfl) pc (by
    simp only [Result.obligs, parent.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨sibling.1, sibling.load 0 (by decide) (by decide),
      par.1, par.load 24 (by decide) (by decide), child.1, child.load 20 (by decide) (by decide)⟩)
  exact ⟨_, run, dest (x := 0x1018) rfl (by decide), kept rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-- The first pass scans the entire initial range. In batch mode
first reject an out-of-range draw, then clip the partner end. -/
theorem Window.range (c : Window im base) (pc : s.pc = loc base 24)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) :
    ∃ t, Steps im s (rowCost s) (rowCost s) t ∧ t.pc = loc base (rowPC s) ∧ Range s t := by
  let a := out base 24 starts.res s
  have run : Steps im s 9 9 a := c.segment starts rfl (by decide) (by intro l; cases l <;> rfl) pc (by
    simp only [Result.obligs, starts.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨p.1, p.load 0 (by decide) (by decide), d.1, d.load 0 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if s.getReg .x7 == 0 then 38 else 33) :=
    branch 0x1038 0x1024 rfl (by decide) (by decide)
  have keep : Kept s a := kept rfl rfl
  by_cases h : s.getReg .x7 = 0
  · simp only [rowCost, rowPC, batch, h, bne_self_eq_false, beq_self_eq_true, Bool.false_and,
      Bool.false_eq_true, if_false, if_true] at ap ⊢
    refine ⟨_, run, ap, ⟨keep, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
    simp only [clipped, batch, h, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false]
    rfl
  have mode : batch s = true := bne_iff_ne.mpr h
  rw [if_neg (mt beq_iff_eq.mp h)] at ap
  let b := out base 33 checkDraw.res a
  have check : Steps im a 2 2 b := c.segment checkDraw rfl (by decide) (by intro l; cases l <;> rfl) ap (by
    simp only [Result.obligs, checkDraw.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨d.1, d.load 44 (by decide) (by decide)⟩)
  have bp : b.pc = loc base (if long s then 51 else 35) :=
    branch 0x1048 0x1008 rfl (by decide) (by decide)
  have keepB := keep.trans (show Kept a b from kept rfl rfl)
  by_cases big : long s = true
  · simp only [rowCost, rowPC, mode, big, Bool.true_and, if_true] at bp ⊢
    refine ⟨_, run.trans check, bp, ⟨keepB, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
    simp only [clipped, mode, big, Bool.not_true, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, if_false]
    rfl
  rw [if_neg big] at bp
  let u := out base 35 checkEnd.res b
  have cmp : Steps im b 2 2 u := c.segment checkEnd rfl (by decide) (by intro l; cases l <;> rfl) bp (by
    simp only [Result.obligs, checkEnd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨p.1, p.load 44 (by decide) (by decide)⟩)
  have up : u.pc = loc base (if within s then 38 else 37) :=
    branch 0x100c 0x1008 rfl (by decide) (by decide)
  have keepU := keepB.trans (show Kept b u from kept rfl rfl)
  have small := Bool.eq_false_iff.mpr big
  simp only [rowCost, rowPC, mode, small, Bool.true_and, Bool.false_eq_true, if_false, if_true]
  by_cases ok : within s = true
  · rw [if_pos ok] at up ⊢
    refine ⟨_, (run.trans check).trans cmp, up, ⟨keepU,rfl,rfl,rfl,rfl,rfl⟩, rfl,rfl,?_⟩
    simp only [clipped, mode, small, ok, Bool.not_true, Bool.not_false, Bool.true_and,
      Bool.false_eq_true, if_false]
    rfl
  rw [if_neg ok] at up ⊢
  have last := c.segment clip rfl (by decide) (by intro l; cases l <;> rfl) up trivial
  refine ⟨_, ((run.trans check).trans cmp).trans last, dest (x := 0x1004) rfl (by decide),
    ⟨keepU.trans (kept rfl rfl),rfl,rfl,rfl,rfl,rfl⟩, rfl,rfl,?_⟩
  rw [clipped, if_pos (by simp [mode, small, Bool.eq_false_iff.mpr ok])]
  rfl


private theorem tested (base : Word) (s : MachineState) :
    (out base 39 exhausted.res s).pc = loc base (if past s then 51 else 40) :=
  branch 0x1030 0x1004 rfl (by decide) (by decide)

theorem Window.exhaust (c : Window im base) (pc : s.pc = loc base 39)
    (stop : past s = true) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = loc base 51 ∧ Cursor s t := by
  have run := c.segment exhausted rfl (by decide) (by intro l; cases l <;> rfl) pc trivial
  have next := tested base s
  rw [if_pos stop] at next
  exact ⟨_, run, next, kept rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


theorem Window.compare (c : Window im base) (pc : s.pc = loc base 39)
    (more : (s.getReg .x16).ult (s.getReg .x22) = true) (valid : Span (s.getReg .x16) 32) :
    ∃ t, Steps im s 4 4 t ∧
      t.pc = loc base (if s.getReg .x21 != label s (s.getReg .x16) then 39 else 43) ∧
      Cursor s t ∧ t.getReg .x16 = s.getReg .x16 + 32 := by
  have run := c.segment exhausted rfl (by decide) (by intro l; cases l <;> rfl) pc trivial
  have next := tested base s
  rw [if_neg (by rw [past, more]; decide)] at next
  have read := c.segment compareLabel rfl (by decide) (by intro l; cases l <;> rfl) next (by
    simp only [Result.obligs, compareLabel.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨valid.1, valid.load 24 (by decide) (by decide)⟩)
  have keep : Kept s (out base 39 exhausted.res s) := kept rfl rfl
  exact ⟨_, run.trans read, branch 0xffc 0x100c rfl (by decide) (by decide),
    ⟨keep.trans (kept rfl rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩


theorem Window.advance (c : Window im base) (pc : s.pc = loc base 51)
    (valid : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = base ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  have run := c.segment increment rfl (by decide) (by intro l; cases l <;> rfl) pc (by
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


private theorem cursor_write {w : Word} (a : Cursor s t) (b : Write t u w) :
    Write s u w := by
  have addr : stateAddr t = stateAddr s := congrArg (· + 24) a.frame
  refine ⟨a.regs.trans b.regs (fun _ h => h) (fun _ h => h), b.frame.trans a.frame,
    addr ▸ b.stored, ?_⟩
  intro p h
  rw [b.keep _ (by rw [addr]; exact h), MachineState.getMem, a.mem]
  rfl

theorem Window.skip (c : Window im base) (pc : s.pc = loc base 39) {n : Nat} (no : Skipped s n) :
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


/-- A match after exactly n unequal labels takes 4*n+9 cycles from
the partner test. Only the cursor half of the state word is replaced. -/
theorem Window.found (c : Window im base)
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
  have stored := cursor_write both write
  rw [savedWord, stateAddr, both.frame, inc, MachineState.getMem, both.mem] at stored
  exact ⟨t, (run.trans test).trans choose, destPC, stored, left, right⟩


/-- Exhausting the partners takes 4*n+5 cycles including the advance
and the jump back to seek. It never reads the first excluded slot. -/
theorem Window.exhausted_range (c : Window im base) (pc : s.pc = loc base 39)
    (valid : Span (s.getReg .x4) 64) {n : Nat} (no : Skipped s n)
    (endOfRow : (slot s n).ult (s.getReg .x22) = false) :
    ∃ t, Steps im s (4*n+5) (4*n+5) t ∧ t.pc = base ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  obtain ⟨u, run, here, a, pos⟩ := c.skip pc no
  obtain ⟨v, test, next, b⟩ := c.exhaust here (by rw [past, pos, a.limit, endOfRow]; rfl)
  have both := a.trans b
  obtain ⟨t, step, destPC, write, inc⟩ := c.advance next (by rw [both.frame]; exact valid)
  have stored := cursor_write both write
  rw [incWord, stateAddr, both.frame, both.step, MachineState.getMem, both.mem] at stored
  rw [both.step] at inc
  exact ⟨t, (run.trans test).trans step, destPC, stored, inc⟩


/-- For any aligned range of n slots, scanning returns the first match
or advances after all n comparisons. The final slot and the no-match
path share the worst-case cost of 4*n+5 ordinary cycles. -/
theorem Window.partners (c : Window im base)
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


end Alias29.U2752.LogHeap.Seek
