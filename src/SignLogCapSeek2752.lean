import SignLogCode2752
import SignLowerSeek
import SignLogHeadScan2752

/-! The capped signer's HT2 seek code. It agrees with the shared middle
seek code except at word 38, where the label read became a call of the
indexed Scan routine at 0x3c18. Every shared step lemma whose blocks
avoid word 38 is restated here over the capped words; see
docs/reduction/SignLogCapSearch2752.md. -/

namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def capCode : List (BitVec 32) := middleCode.set 38 0xc55fe0ef

theorem capCode_at : CodeAt SignerLog.image 0x4f2c capCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem capCode_length : capCode.length = 65 := by decide

def CapShared (im : Image) (base : Word) : Prop := CodeAt im base capCode

variable {im : Image} {base : Word} {i n : Nat} {r : Result} {s t u : MachineState}
  {xs : List (BitVec 32)}

theorem CapShared.segment (c : CapShared im base)
    (run : symRun {} xs 0x1000 n = some r)
    (indep : allPcIndep xs = true) (bound : i+n ≤ 65)
    (same : (capCode.drop i).take n = xs)
    (pc : s.pc = loc base i) (valid : r.obligs s) :
    Steps im s r.steps r.cycles (out base i r s) := by
  have at_ : CodeAt im (loc base i) xs := by
    rw [← same]
    exact CodeAt.sub c i n (capCode_length ▸ bound)
  exact symRun_reloc run indep at_ s pc valid

-- copied from TopSeekDispatch
theorem CapShared.join (c : CapShared im base) (pc : s.pc = loc base 6)
    (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s (joinCost s) (joinCost s) t ∧ t.pc = loc base (joinPC s) ∧
      Children s t := by
  let a := out base 6 children.res s
  have run : Steps im s 9 9 a := c.segment children rfl (by decide) rfl pc (by
    simp only [Result.obligs, children.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨span.load 28 (by decide) (by decide), span.load 16 (by decide) (by decide),
      span.1, span.load 24 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if live s then 24 else 15) :=
    branch 0x1048 0x1024 rfl (by decide) (by decide)
  have keep : Kept s a := kept rfl rfl
  by_cases cur : live s = true
  · simp only [joinCost, joinPC, cur, if_true] at ap ⊢
    exact ⟨a, run, ap, keep, by rw [if_pos (by simp [cur])]; rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [joinCost, joinPC, cur] at ap ⊢
  let b := out base 15 batchTest.res a
  have test : Steps im a 1 1 b := c.segment batchTest rfl (by decide) rfl ap trivial
  have bp : b.pc = loc base (if batch s then 55 else 16) :=
    branch 0x10a0 0x1004 rfl (by decide) (by decide)
  have preserve : Kept s b := keep.trans (kept rfl rfl)
  by_cases mode : batch s = true
  · simp only [mode, if_true] at bp ⊢
    exact ⟨b, run.trans test, bp, preserve, by rw [if_pos (by simp [mode])]; rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  simp only [mode] at bp ⊢
  have child := c.segment descend rfl (by decide) rfl bp trivial
  refine ⟨_, (run.trans test).trans child, dest (x := 0xfc0) rfl (by decide),
    preserve.trans (kept rfl rfl), ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [if_neg (by simp [cur, mode])]
  rfl

theorem CapShared.first_child (c : CapShared im base) (pc : s.pc = loc base 6)
    {p : Word} {q : BitVec 32} (ptr : s.getReg .x4 = p)
    (mode : s.getReg .x7 = 0) (span : Span p 64) (left : s.getWord32 (p + 16) = q)
    (step : s.getWord32 (p + 24) = 0) (cur : s.getWord32 (p + 28) = 0) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = base ∧ t.getReg .x4 = q.zeroExtend 64 ∧ Kept s t := by
  obtain ⟨t, run, next, pre⟩ := c.join pc (by rw [ptr]; exact span)
  have read (off : Nat) : field s off =
      (s.getWord32 (p + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [field, ptr, word_eq_getWord32 span.1]
  have first : field s 16 = q.zeroExtend 64 := by rw [read]; exact congrArg (BitVec.zeroExtend 64) left
  have zero : field s 24 = 0 := by rw [read]; exact congrArg (BitVec.zeroExtend 64) step
  have empty : field s 28 = 0 := by rw [read]; exact congrArg (BitVec.zeroExtend 64) cur
  have inactive : live s = false := by rw [live, empty]; rfl
  have lazy : batch s = false := by rw [batch, mode]; rfl
  have pos := pre.frame
  simp only [joinCost, joinPC, inactive, lazy, Bool.false_eq_true, Bool.false_or, if_false]
    at run next pos
  rw [draw, first, zero, show offset 0 = 0#64 from rfl, BitVec.add_zero] at pos
  rw [loc, Nat.mul_zero, BitVec.add_zero] at next
  exact ⟨t, run, next, pos, pre.toKept⟩

theorem CapShared.initial_root (c : CapShared im base) (pc : s.pc = base)
    {p : Word} {q : BitVec 32} (ptr : s.getReg .x4 = p) (ref : s.getReg .x6 = p)
    (mode : s.getReg .x7 = 0) (span : Span p 64) (left : s.getWord32 (p + 16) = q)
    (step : s.getWord32 (p + 24) = 0) (cur : s.getWord32 (p + 28) = 0) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = base ∧ t.getReg .x4 = q.zeroExtend 64 ∧ Kept s t := by
  let a := out base 0 rootTest.res s
  have start : Steps im s 1 1 a := c.segment rootTest rfl (by decide) rfl
    (by rw [loc, Nat.mul_zero, BitVec.add_zero]; exact pc) trivial
  have here : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have atRoot : root s = true := by rw [root, ptr, ref, beq_self_eq_true]
  rw [if_pos atRoot] at here
  have frame : a.getReg .x4 = p := ptr
  have keep : Kept s a := kept rfl rfl
  obtain ⟨t,run,next,pos,after⟩ := c.first_child here frame mode span left step cur
  exact ⟨t,start.trans run,next,pos,keep.trans after⟩

-- copied from TopSeekRows
theorem CapShared.resume (c : CapShared im base) (pc : s.pc = loc base 18)
    (child : Span (s.getReg .x4) 64) (par : Span (field s 20) 64)
    (sibling : Span (s.getReg .x4 ^^^ 64) 64) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = loc base 24 ∧ Kept s t ∧
      t.getReg .x4 = field s 20 ∧ t.getReg .x9 = s.getReg .x4 ∧
      t.getReg .x8 = s.getReg .x4 ^^^ 64 ∧
      t.getReg .x13 = word s (field s 20) 24 ∧
      t.getReg .x14 = side (word s (field s 20) 24) ∧
      t.getReg .x16 = first s (s.getReg .x4 ^^^ 64) := by
  have run := c.segment parent rfl (by decide) rfl pc (by
    simp only [Result.obligs, parent.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨sibling.1, sibling.load 0 (by decide) (by decide),
      par.1, par.load 24 (by decide) (by decide), child.1, child.load 20 (by decide) (by decide)⟩)
  exact ⟨_, run, dest (x := 0x1018) rfl (by decide), kept rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CapShared.range (c : CapShared im base) (pc : s.pc = loc base 24)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) :
    ∃ t, Steps im s (rowCost s) (rowCost s) t ∧ t.pc = loc base (rowPC s) ∧ Range s t := by
  let a := out base 24 starts.res s
  have run : Steps im s 9 9 a := c.segment starts rfl (by decide) rfl pc (by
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
  have check : Steps im a 2 2 b := c.segment checkDraw rfl (by decide) rfl ap (by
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
  have cmp : Steps im b 2 2 u := c.segment checkEnd rfl (by decide) rfl bp (by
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
  have last := c.segment clip rfl (by decide) rfl up trivial
  refine ⟨_, ((run.trans check).trans cmp).trans last, dest (x := 0x1004) rfl (by decide),
    ⟨keepU.trans (kept rfl rfl),rfl,rfl,rfl,rfl,rfl⟩, rfl,rfl,?_⟩
  rw [clipped, if_pos (by simp [mode, small, Bool.eq_false_iff.mpr ok])]
  rfl

-- copied from TopSeekPartner
private theorem tested (base : Word) (s : MachineState) :
    (out base 39 exhausted.res s).pc = loc base (if past s then 51 else 40) :=
  branch 0x1030 0x1004 rfl (by decide) (by decide)

theorem CapShared.exhaust (c : CapShared im base) (pc : s.pc = loc base 39)
    (stop : past s = true) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = loc base 51 ∧ Cursor s t := by
  have run := c.segment exhausted rfl (by decide) rfl pc trivial
  have next := tested base s
  rw [if_pos stop] at next
  exact ⟨_, run, next, kept rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CapShared.compare (c : CapShared im base) (pc : s.pc = loc base 39)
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

theorem CapShared.advance (c : CapShared im base) (pc : s.pc = loc base 51)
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

private theorem Cursor.write {w : Word} (a : Cursor s t) (b : Write t u w) :
    Write s u w := by
  have addr : stateAddr t = stateAddr s := congrArg (· + 24) a.frame
  refine ⟨a.regs.trans b.regs (fun _ h => h) (fun _ h => h), b.frame.trans a.frame,
    addr ▸ b.stored, ?_⟩
  intro p h
  rw [b.keep _ (by rw [addr]; exact h), MachineState.getMem, a.mem]
  rfl

theorem CapShared.skip (c : CapShared im base) (pc : s.pc = loc base 39) {n : Nat} (no : Skipped s n) :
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

theorem CapShared.found (c : CapShared im base)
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

theorem CapShared.exhausted_range (c : CapShared im base) (pc : s.pc = loc base 39)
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

theorem CapShared.partners (c : CapShared im base)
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

open LowerSeek (fullIndex matchedIndex)

/-- The lower seek dispatch on the capped words, as in `LowerSeek.Site.seek`. -/
theorem CapShared.seek (c : CapShared im base) (ne : base ≠ 0x3954) (pc : s.pc = base)
    (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s (seekCost s) (seekCost s) t ∧ t.pc = loc base (LowerSeek.seekPC base s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  let a := out base 0 rootTest.res s
  have start : Steps im s 1 1 a := c.segment rootTest rfl (by decide) rfl
    (by rw [loc,Nat.mul_zero,BitVec.add_zero]; exact pc) trivial
  have ap : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have ka : Kept s a := kept rfl rfl
  by_cases hr : root s = true
  · simp only [seekCost,LowerSeek.seekPC,hr,if_true] at ap ⊢
    exact ⟨a,start,ap,rfl,ka⟩
  simp only [seekCost,LowerSeek.seekPC,if_neg hr,fullIndex,if_neg ne] at ap ⊢
  let b := out base 1 LowerSeek.room.res a
  have test : Steps im a 3 3 b := c.segment LowerSeek.room rfl (by decide) rfl ap (by
    simp only [Result.obligs,LowerSeek.room.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.load 8 (by decide) (by decide),span.1,span.load 4 (by decide) (by decide)⟩)
  have bp : b.pc = loc base (if full s then 175 else 4) :=
    branch 0x12b8 0x100c (by
      simp only [LowerSeek.room.res,E.eval,CmpOp.eval,UnOp.eval,LoadKind.fromWord,
        full,field,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
      rfl) (by decide) (by decide)
  have kb : Kept s b := ka.trans (kept rfl rfl)
  by_cases hf : full s = true
  · rw [if_pos hf] at bp
    rw [if_pos hf,if_pos hf]
    exact ⟨b,start.trans test,bp,rfl,kb⟩
  rw [if_neg hf] at bp
  rw [if_neg hf,if_neg hf]
  have last := c.segment tipTest rfl (by decide) rfl bp (by
    simp only [Result.obligs,tipTest.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.1,span.load 16 (by decide) (by decide)⟩)
  exact ⟨_,(start.trans test).trans last,branch 0x10f4 0x1008 rfl (by decide) (by decide),
    rfl,kb.trans (kept rfl rfl)⟩

/-- Saving the cursor and ordering the pair, as in `LowerSeek.Site.matched`. -/
theorem CapShared.matched (c : CapShared im base) : Matched im base 115 := by
  intro s pc valid
  let a := out base 43 putCursor.res s
  have saved : Steps im s 2 2 a := c.segment putCursor rfl (by decide) rfl pc (by
    simp only [Result.obligs,putCursor.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨valid.1,valid.load 28 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if s.getReg .x14 != 0 then 48 else 45) :=
    branch 0x1014 0x1008 rfl (by decide) (by decide)
  have update : Write s a (savedWord s) := by
    have mem (p : Word) : a.getMem p =
        if p = stateAddr s then savedWord s else s.getMem p := rfl
    exact ⟨SymState.regsPreserved (st := putCursor.res.st) (by decide) s _,rfl,
      (mem _).trans (if_pos rfl),fun p h => (mem p).trans (if_neg h)⟩
  have carry (t : MachineState) (k : Kept a t) (frame : t.getReg .x4 = s.getReg .x4) :
      Write s t (savedWord s) :=
    ⟨update.regs.trans k.regs (fun _ h => h) (fun _ h => h),frame,
      (congrFun k.mem _).trans update.stored,fun p h => (congrFun k.mem p).trans (update.keep p h)⟩
  have minus : s.getReg .x16 + 18446744073709551584#64 = s.getReg .x16 - 32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  by_cases side : (s.getReg .x14 != 0) = true
  · rw [if_pos side] at ap
    rw [if_pos side,if_pos side]
    have choice := c.segment LowerSeek.right rfl (by decide) rfl ap trivial
    exact ⟨_,saved.trans choice,dest (x := 0x110c) rfl (by decide),
      carry _ (kept rfl rfl) rfl,minus,rfl⟩
  · rw [if_neg side] at ap
    rw [if_neg side,if_neg side]
    have choice := c.segment LowerSeek.left rfl (by decide) rfl ap trivial
    exact ⟨_,saved.trans choice,dest (x := 0x1118) rfl (by decide),
      carry _ (kept rfl rfl) rfl,rfl,minus⟩


/-- Word 38 of the capped HT2 seek calls the indexed Scan routine. -/
theorem capCall (c : CapShared im 0x4f2c) (pc : s.pc = 0x4fc4) :
    Steps im s 1 1 ((s.setReg .x1 0x4fc8).setPC 0x3c18) := by
  refine LogHeads.Append.one (m := .jal .x1 (0x3c18 - 0x4fc4))
    (CodeAt.fetch_at c 38 _ rfl s (by rw [pc]; rfl)) rfl rfl ?_
  rw [Micro.exec,pc]
  rfl

/-- Below the root the routine only reads the label and returns to word 39,
so the call costs three instructions more than the old label read. -/
theorem capLabel (c : CapShared im 0x4f2c) (site : LogHeads.Scan.Placed im)
    (pc : s.pc = 0x4fc4) (valid : accessValid (s.getReg .x20 + 24) 4 = true)
    (deep : s.getReg .x4 ≠ s.getReg .x6) :
    Steps im s 4 4
      (((s.setReg .x1 0x4fc8).setReg .x21 (LogHeads.Scan.label s)).setPC 0x4fc8) := by
  have call := capCall c pc
  have ret := LogHeads.Scan.deeper site (s := (s.setReg .x1 0x4fc8).setPC 0x3c18)
    rfl valid deep
  exact call.trans ret

#print axioms capCode_at
#print axioms capCall
#print axioms capLabel
#print axioms CapShared.segment
#print axioms CapShared.join
#print axioms CapShared.first_child
#print axioms CapShared.initial_root
#print axioms CapShared.resume
#print axioms CapShared.range
#print axioms CapShared.exhaust
#print axioms CapShared.compare
#print axioms CapShared.advance
#print axioms CapShared.skip
#print axioms CapShared.found
#print axioms CapShared.exhausted_range
#print axioms CapShared.partners
#print axioms CapShared.seek
#print axioms CapShared.matched
end Alias29.U2752.TopSeek
