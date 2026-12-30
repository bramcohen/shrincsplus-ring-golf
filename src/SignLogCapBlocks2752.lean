import SignLogCapCode2752
import Alias29PkCalls
import WordMem

/-! See docs/reduction/SignLogCapSearch2752.md. Exact effects of the
blocks of the capped HT2 engine that build and close a record: the
record build, the twin scan, the finish and the full miss. -/
namespace Alias29.U2752.CapEngine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc out dest branch Span word Kept kept)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {im : Image} {base : Word} {s : MachineState}

/-- Word 169: close the new record (END += 32) and return to the parent. -/
theorem finish_run (c : CodeAt im base front) (pc : s.pc = loc base 169)
    (frame : Span (s.getReg .x4) 64) (mode : s.getReg .x7 = 0) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = loc base 18 ∧
      t.getReg .x16 = s.getReg .x8 + 32 ∧
      (∀ r, r ≠ .x16 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = if a = s.getReg .x4 then
        replaceWord32 (s.getMem (s.getReg .x4)) 1 ((s.getReg .x8 + 32).truncate 32)
        else s.getMem a) := by
  have run := segment c (by decide) finish (by decide) (by decide) pc (by
    simp only [Result.obligs, finish.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨frame.1, frame.load 4 (by decide) (by decide)⟩)
  refine ⟨_, run, ?_, rfl, ?_, fun a => ?_⟩
  · have b := branch (r := finish.res) (s := s) (base := base) (i := 169) (j := 18) (k := 172)
      (test := s.getReg .x7 == 0) 0xda4 0x100c rfl (by decide) (by decide)
    rw [b, mode]
    rfl
  · intro r hr
    cases r <;> first | rfl | exact absurd rfl hr
  · simp only [out, SymState.toState_getMem, finish.res, memEval_cons, memEval_nil, Addr.eval,
      E.eval, BinOp.eval, StoreKind.merge, BitVec.add_zero]
    rfl

/-- Registers and memory unchanged. -/
def Same (s t : MachineState) : Prop := (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a

/-- Registers but one, and memory, unchanged. -/
def SameBut (x : Reg) (s t : MachineState) : Prop :=
  (∀ r, r ≠ x → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a

/-- Word 158, the end of the earlier records. -/
theorem twin_end (c : CodeAt im base front) (pc : s.pc = loc base 158) :
    ∃ t, Steps im s 1 1 t ∧
      t.pc = loc base (if s.getReg .x16 == s.getReg .x8 then 169 else 159) ∧ Same s t := by
  have run := segment c (by decide) twinEnd (by decide) (by decide) pc trivial
  refine ⟨_, run, branch (r := twinEnd.res) (test := s.getReg .x16 == s.getReg .x8)
    0x102c 0x1004 rfl (by decide) (by decide), fun r => by cases r <;> rfl, fun a => rfl⟩

/-- Words 159-160: compare the low limb of an earlier record. -/
theorem twin_lo (c : CodeAt im base front) (pc : s.pc = loc base 159)
    (valid : accessValid (s.getReg .x16) 8 = true) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = loc base (if s.getMem (s.getReg .x16) != s.getReg .x13 then 167 else 161) ∧
      SameBut .x19 s t := by
  have run := segment c (by decide) twinLo (by decide) (by decide) pc (by
    simp only [Result.obligs, twinLo.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero]
    exact valid)
  refine ⟨_, run, branch (r := twinLo.res)
    (test := s.getMem (s.getReg .x16) != s.getReg .x13)
    0x1020 0x1008 rfl (by decide) (by decide), fun r hr => by cases r <;> first | rfl | exact absurd rfl hr,
    fun a => rfl⟩

/-- Words 161-162: compare the high limb. -/
theorem twin_hi (c : CodeAt im base front) (pc : s.pc = loc base 161)
    (valid : accessValid (s.getReg .x16 + 8) 8 = true) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = loc base (if s.getMem (s.getReg .x16 + 8) != s.getReg .x15 then 167 else 163) ∧
      SameBut .x19 s t := by
  have run := segment c (by decide) twinHi (by decide) (by decide) pc (by
    simp only [Result.obligs, twinHi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact valid)
  refine ⟨_, run, branch (r := twinHi.res)
    (test := s.getMem (s.getReg .x16 + 8) != s.getReg .x15)
    0x1018 0x1008 rfl (by decide) (by decide), fun r hr => by cases r <;> first | rfl | exact absurd rfl hr,
    fun a => rfl⟩

/-- Words 167-168: step to the next earlier record. -/
theorem twin_next (c : CodeAt im base front) (pc : s.pc = loc base 167) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = loc base 158 ∧
      t.getReg .x16 = s.getReg .x16 + 32 ∧
      (∀ r, r ≠ .x16 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have run := segment c (by decide) twinNext (by decide) (by decide) pc trivial
  refine ⟨_, run, dest (x := 0xfdc) rfl (by decide), rfl, ?_, fun a => rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd rfl hr

/-- Words 163-166: a twin; flag both records and stop the scan. -/
theorem twin_mark (c : CodeAt im base front) (pc : s.pc = loc base 163)
    (new : Span (s.getReg .x8) 32) (old : Span (s.getReg .x16) 32)
    (apart : s.getReg .x8 ≠ s.getReg .x16) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = loc base 169 ∧ t.getReg .x26 = 1 ∧
      (∀ r, r ≠ .x26 → t.getReg r = s.getReg r) ∧
      ∀ a, a ≠ s.getReg .x8 + 24 → a ≠ s.getReg .x16 + 24 → t.getMem a = s.getMem a := by
  have run := segment c (by decide) twinMark (by decide) (by decide) pc (by
    simp only [Result.obligs, twinMark.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    refine ⟨fun e => apart (by simpa using congrArg (· - (24#64)) e), new.1,
      new.load 0x1c (by decide) (by decide), old.1, old.load 0x1c (by decide) (by decide)⟩)
  refine ⟨_, run, dest (x := 0x1018) rfl (by decide), rfl, ?_, ?_⟩
  · intro r hr
    cases r <;> first | rfl | exact absurd rfl hr
  · intro a h8 h16
    have h8' : ¬ a = s.getReg .x8 + 24#64 := h8
    have h16' : ¬ a = s.getReg .x16 + 24#64 := h16
    simp only [out, SymState.toState_getMem, twinMark.res, memEval_cons, memEval_nil, Addr.eval,
      E.eval, h8', h16', if_false]

theorem span8 {p : Word} {n : Nat} (h : Span p n) (off : Word) (al : off.toNat % 8 = 0)
    (fit : off.toNat + 8 ≤ n) : accessValid (p + off) 8 = true := by
  obtain ⟨aligned, bound⟩ := h
  unfold MEMORY_BYTES at bound
  have val : (p+off).toNat = p.toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat <;> simp only [MEMORY_BYTES, val] <;> omega

theorem ofNat_step (k : Nat) :
    BitVec.ofNat 64 (32*(k+1)) = (32 : Word) + BitVec.ofNat 64 (32*k) := by
  rw [show 32*(k+1) = 32 + 32*k by omega, BitVec.ofNat_add]
  rfl

theorem add_ne_self {x : Word} {n : Nat} (h0 : 0 < n) (h : n < 2^64) :
    x ≠ x + BitVec.ofNat 64 n := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  have := x.isLt
  omega

/-- The twin scan, words 158-168: the new record at x8 meets the k earlier
records from x16; it stops at the first twin, flagging both, or at the
end. -/
theorem twin_scan (c : CodeAt im base front) (k : Nat) : ∀ s : MachineState,
    s.pc = loc base 158 → s.getReg .x8 = s.getReg .x16 + BitVec.ofNat 64 (32*k) →
    32*k < 2^64 → (∀ i, i ≤ k → Span (s.getReg .x16 + BitVec.ofNat 64 (32*i)) 32) →
    ∃ t n, Steps im s n n t ∧ n ≤ 7*k + 2 ∧ t.pc = loc base 169 ∧
      (∀ r, r ≠ .x16 → r ≠ .x19 → r ≠ .x26 → t.getReg r = s.getReg r) ∧
      ∀ a, a ≠ s.getReg .x8 + 24 →
        (∀ i, i < k → a ≠ s.getReg .x16 + BitVec.ofNat 64 (32*i) + 24) →
        t.getMem a = s.getMem a := by
  induction k with
  | zero =>
    intro s pc e8 _ _
    obtain ⟨t, run, tpc, same⟩ := twin_end c pc
    have eq : (s.getReg .x16 == s.getReg .x8) = true := by
      rw [e8]; simp
    rw [eq, if_pos rfl] at tpc
    exact ⟨t, 1, run, by omega, tpc, fun r _ _ _ => same.1 r, fun a _ _ => same.2 a⟩
  | succ k ih =>
    intro s pc e8 lt sp
    have sp0 : Span (s.getReg .x16) 32 := by simpa using sp 0 (by omega)
    have spk : Span (s.getReg .x8) 32 := by rw [e8]; exact sp (k+1) (Nat.le_refl _)
    have apart : s.getReg .x8 ≠ s.getReg .x16 := by
      rw [e8]; exact fun e => add_ne_self (by omega) lt e.symm
    obtain ⟨u1, r1, pc1, same1⟩ := twin_end c pc
    have ne : (s.getReg .x16 == s.getReg .x8) = false := by
      rw [beq_eq_false_iff_ne]; exact fun e => apart e.symm
    rw [ne] at pc1
    simp only [Bool.false_eq_true, ↓reduceIte] at pc1
    have g16 : u1.getReg .x16 = s.getReg .x16 := same1.1 _
    -- from a state at word 167 with only x19 changed: step and recurse
    have next : ∀ (u : MachineState) (m : Nat), Steps im s m m u → m ≤ 5 →
        u.pc = loc base 167 → SameBut .x19 s u →
        ∃ t n, Steps im s n n t ∧ n ≤ 7*(k+1) + 2 ∧ t.pc = loc base 169 ∧
          (∀ r, r ≠ .x16 → r ≠ .x19 → r ≠ .x26 → t.getReg r = s.getReg r) ∧
          ∀ a, a ≠ s.getReg .x8 + 24 →
            (∀ i, i < k+1 → a ≠ s.getReg .x16 + BitVec.ofNat 64 (32*i) + 24) →
            t.getMem a = s.getMem a := by
      intro u m ru m5 upc su
      obtain ⟨d, rd, dpc, d16, dregs, dmem⟩ := twin_next c upc
      have u16 : u.getReg .x16 = s.getReg .x16 := su.1 _ (by decide)
      have u8 : u.getReg .x8 = s.getReg .x8 := su.1 _ (by decide)
      have d8 : d.getReg .x8 = s.getReg .x8 := (dregs _ (by decide)).trans u8
      have d16' : d.getReg .x16 = s.getReg .x16 + 32 := by rw [d16, u16]
      have e8' : d.getReg .x8 = d.getReg .x16 + BitVec.ofNat 64 (32*k) := by
        rw [d8, d16', e8, ofNat_step, BitVec.add_assoc]
      have sp' : ∀ i, i ≤ k → Span (d.getReg .x16 + BitVec.ofNat 64 (32*i)) 32 := by
        intro i hi
        rw [d16', BitVec.add_assoc, ← ofNat_step]
        exact sp (i+1) (by omega)
      obtain ⟨t, n, rt, hn, tpc, tregs, tmem⟩ := ih d dpc e8' (by omega) sp'
      refine ⟨t, m + 2 + n, (ru.trans rd).trans rt, by omega, tpc, ?_, ?_⟩
      · intro r a b e
        rw [tregs r a b e, dregs r a]
        exact su.1 r b
      · intro a h8 hi
        rw [tmem a (by rwa [d8]) ?_, dmem a, su.2 a]
        intro i lt' e
        apply hi (i+1) (by omega)
        rw [e, d16', ofNat_step]; simp only [BitVec.add_assoc]
    have v0 : accessValid (u1.getReg .x16) 8 = true := by
      rw [g16]; simpa using span8 sp0 0 (by decide) (by decide)
    obtain ⟨u2, r2, pc2, same2⟩ := twin_lo c pc1 v0
    have s2 : SameBut .x19 s u2 :=
      ⟨fun r hr => (same2.1 r hr).trans (same1.1 r), fun a => (same2.2 a).trans (same1.2 a)⟩
    cases hl : (u1.getMem (u1.getReg .x16) != u1.getReg .x13)
    · rw [hl] at pc2
      simp only [Bool.false_eq_true, ↓reduceIte] at pc2
      have v8 : accessValid (u2.getReg .x16 + 8) 8 = true := by
        rw [s2.1 _ (by decide)]; exact span8 sp0 8 (by decide) (by decide)
      obtain ⟨u3, r3, pc3, same3⟩ := twin_hi c pc2 v8
      have s3 : SameBut .x19 s u3 :=
        ⟨fun r hr => (same3.1 r hr).trans (s2.1 r hr), fun a => (same3.2 a).trans (s2.2 a)⟩
      cases hh : (u2.getMem (u2.getReg .x16 + 8) != u2.getReg .x15)
      · rw [hh] at pc3
        simp only [Bool.false_eq_true, ↓reduceIte] at pc3
        have n8 : Span (u3.getReg .x8) 32 := by rw [s3.1 _ (by decide)]; exact spk
        have o16 : Span (u3.getReg .x16) 32 := by rw [s3.1 _ (by decide)]; exact sp0
        have ap : u3.getReg .x8 ≠ u3.getReg .x16 := by
          rw [s3.1 _ (by decide), s3.1 _ (by decide)]; exact apart
        obtain ⟨t, r4, tpc, t26, tregs, tmem⟩ := twin_mark c pc3 n8 o16 ap
        refine ⟨t, 1 + 2 + 2 + 4, ((r1.trans r2).trans r3).trans r4, by omega, tpc, ?_, ?_⟩
        · intro r _ b e
          rw [tregs r e]; exact s3.1 r b
        · intro a h8 hi
          have h0 : a ≠ s.getReg .x16 + 24 := by simpa using hi 0 (by omega)
          rw [tmem a (by rwa [s3.1 _ (by decide)]) (by rwa [s3.1 _ (by decide)]), s3.2 a]
      · rw [hh] at pc3
        simp only [↓reduceIte] at pc3
        exact next u3 (1+2+2) ((r1.trans r2).trans r3) (by omega) pc3 s3
    · rw [hl] at pc2
      simp only [↓reduceIte] at pc2
      exact next u2 (1+2) (r1.trans r2) (by omega) pc2 s2

/-- Two addresses within memory differ when their offsets from their bases do. -/
theorem sep_ne {p q i j : Word} (hp : p.toNat + i.toNat < MEMORY_BYTES)
    (hq : q.toNat + j.toNat < MEMORY_BYTES) (h : p.toNat + i.toNat ≠ q.toNat + j.toNat) :
    p + i ≠ q + j := by
  intro e
  have := congrArg BitVec.toNat e
  unfold MEMORY_BYTES at hp hq
  rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  exact h this

/-- The record a frame appends at: its END word. -/
def endOf (s : MachineState) : Word := (UnOp.ld LoadKind.wu 4).eval (s.getMem (s.getReg .x4))

/-- The frame's parent, word 20. -/
def parentOf (s : MachineState) : Word :=
  (UnOp.ld LoadKind.wu 4).eval (s.getMem (s.getReg .x4 + 16#64))

/-- Words 130-156: write the new record at END (two limbs, the two links
x17 and x18, its bucket and a clear twin flag). -/
theorem build_run (c : CodeAt im base front) (pc : s.pc = loc base 130)
    (frame : Span (s.getReg .x4) 64) (buf : Span (s.getReg .x12) 24)
    (rec : Span (endOf s) 32) (par : Span (parentOf s) 16)
    (sepP : (parentOf s).toNat + 16 ≤ (endOf s).toNat)
    (sepF : (s.getReg .x4).toNat + 64 ≤ (endOf s).toNat) :
    ∃ t, Steps im s 27 45 t ∧ t.pc = loc base 157 ∧ t.getReg .x8 = endOf s ∧
      (∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x19 →
        t.getReg r = s.getReg r) ∧
      (∀ a, a ≠ endOf s → a ≠ endOf s + 8 → a ≠ endOf s + 16 → a ≠ endOf s + 24 →
        t.getMem a = s.getMem a) ∧
      t.getMem (endOf s + 16) = replaceWord32 (replaceWord32 (s.getMem (endOf s + 16)) 0
        ((s.getReg .x17).truncate 32)) 1 ((s.getReg .x18).truncate 32) ∧
      t.getReg .x9 = (UnOp.ld LoadKind.wu 4).eval (s.getMem (parentOf s + 8#64)) ∧
      (t.getReg .x9 ≠ 0 → (t.getReg .x16).toNat < (t.getReg .x9).toNat) ∧
      t.getMem (endOf s + 24) = replaceWord32 (replaceWord32 (s.getMem (endOf s + 24)) 0
        ((t.getReg .x16).truncate 32)) 1 0 := by
  have r2 := rec.2; have p2 := par.2; have f2 := frame.2
  unfold MEMORY_BYTES at r2 p2 f2
  have ne : ∀ {p q i j : Word}, p.toNat + i.toNat < MEMORY_BYTES →
      q.toNat + j.toNat < MEMORY_BYTES → p.toNat + i.toNat ≠ q.toNat + j.toNat →
      p + i ≠ q + j := sep_ne
  have run := segment c (by decide) build (by decide) (by decide) pc (by
    simp only [Result.obligs, build.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    refine ⟨rec.load 28 (by decide) (by decide), rec.load 24 (by decide) (by decide),
      ne ?_ ?_ ?_, ne ?_ ?_ ?_, ne ?_ ?_ ?_, par.1, par.load 12 (by decide) (by decide),
      ne ?_ ?_ ?_, ne ?_ ?_ ?_, ne ?_ ?_ ?_, frame.load 20 (by decide) (by decide),
      rec.load 20 (by decide) (by decide), rec.1, rec.load 16 (by decide) (by decide),
      span8 rec 8 (by decide) (by decide), span8 rec 0 (by decide) (by decide), frame.1,
      frame.load 4 (by decide) (by decide), span8 buf 16 (by decide) (by decide),
      span8 buf 8 (by decide) (by decide), span8 buf 0 (by decide) (by decide)⟩
    all_goals
      first
      | (change _ + (_ : Word).toNat < 2^24; simp only [BitVec.toNat_ofNat]; unfold endOf parentOf at *; omega)
      | (simp only [BitVec.toNat_ofNat]; unfold endOf parentOf at *; omega))
  refine ⟨_, run, dest (x := 0x106c) rfl (by decide), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h8 h9 h13 h14 h15 h16 h19
    cases r <;> first | rfl | exact absurd rfl h8 | exact absurd rfl h9 | exact absurd rfl h13 | exact absurd rfl h14 | exact absurd rfl h15 | exact absurd rfl h16 | exact absurd rfl h19
  · intro a a0 a8 a16 a24
    have a0' : ¬ a = endOf s + 0#64 := by rwa [BitVec.add_zero]
    have a8' : ¬ a = endOf s + 8#64 := a8
    have a16' : ¬ a = endOf s + 16#64 := a16
    have a24' : ¬ a = endOf s + 24#64 := a24
    unfold endOf at a0' a8' a16' a24'
    simp only [out, SymState.toState_getMem, build.res, memEval_cons, memEval_nil, Addr.eval,
      E.eval, a0', a8', a16', a24', if_false]
  · have d : ¬ endOf s + 16#64 = endOf s + 24#64 := by
      intro e; rw [BitVec.add_right_inj] at e; exact absurd e (by decide)
    rw [show endOf s + 16 = endOf s + 16#64 from rfl]
    unfold endOf at d ⊢
    simp only [out, SymState.toState_getMem, build.res, memEval_cons, memEval_nil, Addr.eval,
      E.eval, d, if_false, if_true, BinOp.eval, StoreKind.merge]
  · rfl
  · intro nz
    have key : ∀ y d : Word, d ≠ 0 → (rv64_remu y d).toNat < d.toNat := by
      intro y d h
      unfold rv64_remu
      rw [if_neg (by simpa using h), BitVec.toNat_umod]
      exact Nat.mod_lt _ (by
        rcases Nat.eq_zero_or_pos d.toNat with z | z
        · exact absurd (BitVec.eq_of_toNat_eq (by rw [z]; rfl)) h
        · exact z)
    exact key _ _ nz
  · rw [show endOf s + 24 = endOf s + 24#64 from rfl]
    unfold endOf
    simp only [out, SymState.toState_getMem, build.res, memEval_cons, memEval_nil, Addr.eval,
      E.eval, if_false, if_true, BinOp.eval, StoreKind.merge]
    rfl

/-- Word 157 calls the indexed append routine at 0x3c54. -/
theorem call_run (c : CodeAt im 0x4f2c front) (pc : s.pc = 0x51a0) :
    Steps im s 1 1 ((s.setReg .x1 0x51a4).setPC 0x3c54) := by
  have hf : fetch im s = some (.base (.JAL .x1 0x1feab4#21)) :=
    (CodeAt.fetch_at c 157 _ rfl s (by rw [pc]; rfl)).trans rfl
  have run := Steps.of_jal_ra hf
  rw [show s.pc + 4#64 = 0x51a4 by rw [pc]; rfl,
    show s.pc + signExtend21 0x1feab4#21 = 0x3c54 by rw [pc]; decide] at run
  exact run

/-- The routine below the root's children: x16 := START, return. -/
theorem helper_deep (c : CodeAt im 0x3c54 helperCode) (pc : s.pc = 0x3c54)
    (frame : Span (s.getReg .x4) 64) (deep : parentOf s ≠ s.getReg .x6) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x16 = (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x4)) ∧
      (∀ r, r ≠ .x9 → r ≠ .x16 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have c1 : CodeAt im 0x3c54 (helperCode.take 2) := by
    have := CodeAt.sub c 0 2 (by decide)
    rwa [show (helperCode.drop 0).take 2 = helperCode.take 2 by decide,
      show (0x3c54 : Word) + BitVec.ofNat 64 (4*0) = 0x3c54 by decide] at this
  have c2 : CodeAt im 0x3c5c (helperCode.drop 2) := by
    have := CodeAt.sub c 2 2 (by decide)
    rwa [show (helperCode.drop 2).take 2 = helperCode.drop 2 by decide,
      show (0x3c54 : Word) + BitVec.ofNat 64 (4*2) = 0x3c5c by decide] at this
  have r1 := symRun_sound helperTest c1 s pc (by
    simp only [Result.obligs, helperTest.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨frame.1, frame.load 20 (by decide) (by decide)⟩)
  let a := helperTest.res.toState s
  have apc : a.pc = 0x3c5c := by
    change (if _ then _ else _) = _
    rw [if_neg]
    · rfl
    · intro h
      apply deep
      simpa [CmpOp.eval, E.eval, BinOp.eval, parentOf] using h
  have r2 := symRun_sound helperLoad c2 a apc (by
    simp only [Result.obligs, helperLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨frame.1, frame.load 0 (by decide) (by decide)⟩)
  refine ⟨_, r1.trans r2, rfl, rfl, ?_, fun x => rfl⟩
  intro r h9 h16
  cases r <;> first | rfl | exact absurd rfl h9 | exact absurd rfl h16

theorem lt_ne {p q : Word} (o : Word) (hq : q.toNat + o.toNat < 2^64) (h : p.toNat < q.toNat) :
    p ≠ q + o := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hq] at this
  omega

theorem slot_toNat {p : Word} {i : Nat} (hp : p.toNat < 2^24) (hi : i ≤ 2^24) :
    (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- Words 157-171 and the routine: after the build, scan the k earlier
records for a twin, close the record (END += 32) and return to the
parent at word 18. -/
theorem close_run (c : CodeAt im 0x4f2c front) (hc : CodeAt im 0x3c54 helperCode)
    (pc : s.pc = 0x51a0) (frame : Span (s.getReg .x4) 64) (deep : parentOf s ≠ s.getReg .x6)
    (mode : s.getReg .x7 = 0) (k : Nat)
    (e8 : s.getReg .x8 = (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x4)) +
      BitVec.ofNat 64 (32*k))
    (small : 32*k ≤ 2^24)
    (slots : ∀ i, i ≤ k → Span ((UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x4)) +
      BitVec.ofNat 64 (32*i)) 32)
    (sepF : (s.getReg .x4).toNat + 64 ≤ ((UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x4))).toNat) :
    ∃ t n, Steps im s n n t ∧ n ≤ 7*k + 10 ∧ t.pc = loc 0x4f2c 18 ∧
      t.getReg .x16 = s.getReg .x8 + 32 ∧
      (∀ r, r ≠ .x1 → r ≠ .x9 → r ≠ .x16 → r ≠ .x19 → r ≠ .x26 → t.getReg r = s.getReg r) ∧
      t.getMem (s.getReg .x4) = replaceWord32 (s.getMem (s.getReg .x4)) 1
        ((s.getReg .x8 + 32).truncate 32) ∧
      ∀ a, a ≠ s.getReg .x4 → a ≠ s.getReg .x8 + 24 →
        (∀ i, i < k → a ≠ (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x4)) +
          BitVec.ofNat 64 (32*i) + 24) →
        t.getMem a = s.getMem a := by
  have r1 := call_run c pc
  obtain ⟨u, r2, upc, u16, uregs, umem⟩ :=
    helper_deep (s := (s.setReg .x1 0x51a4).setPC 0x3c54) hc rfl frame deep
  have ux4 : u.getReg .x4 = s.getReg .x4 := uregs _ (by decide) (by decide)
  have ux8 : u.getReg .x8 = s.getReg .x8 := uregs _ (by decide) (by decide)
  have g1 : ((s.setReg .x1 0x51a4).setPC 0x3c54).getReg .x1 = 0x51a4 := rfl
  have upc' : u.pc = loc 0x4f2c 158 := by rw [upc, g1]; decide
  have umem' : ∀ a, u.getMem a = s.getMem a := umem
  have ustart : u.getReg .x16 = (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x4)) := by
    rw [u16]; rfl
  obtain ⟨v, n, r3, hn, vpc, vregs, vmem⟩ := twin_scan c k u upc'
    (by rw [ux8, ustart, e8]) (by omega) (by rw [ustart]; exact slots)
  have vx4 : v.getReg .x4 = s.getReg .x4 := by
    rw [vregs _ (by decide) (by decide) (by decide), ux4]
  have vx8 : v.getReg .x8 = s.getReg .x8 := by
    rw [vregs _ (by decide) (by decide) (by decide), ux8]
  have vx7 : v.getReg .x7 = 0 := by
    rw [vregs _ (by decide) (by decide) (by decide), uregs _ (by decide) (by decide)]
    exact mode
  obtain ⟨t, r4, tpc, t16, tregs, tmem⟩ := finish_run c vpc (by rw [vx4]; exact frame) vx7
  have st : ((UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x4))).toNat + 32 ≤ 2^24 := by
    simpa [MEMORY_BYTES] using (slots 0 (Nat.zero_le _)).2
  have below : ∀ i, i ≤ k → s.getReg .x4 ≠
      (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x4)) + BitVec.ofNat 64 (32*i) + 24 := by
    intro i hi
    have t24 : (24 : Word).toNat = 24 := rfl
    apply lt_ne
    · rw [slot_toNat (by omega) (by omega)]; omega
    · rw [slot_toNat (by omega) (by omega)]; omega
  have far : ∀ a, a = s.getReg .x4 → v.getMem a = s.getMem a := by
    intro a ha
    rw [vmem a ?_ ?_, umem']
    · rw [ha, ux8, e8]; exact below k (Nat.le_refl _)
    · intro i hi
      rw [ustart, ha]; exact below i (by omega)
  refine ⟨t, 1 + 4 + n + 3, ((r1.trans r2).trans r3).trans r4, by omega, tpc, ?_, ?_, ?_, ?_⟩
  · rw [t16, vx8]
  · intro r h1 h9 h16 h19 h26
    rw [tregs r h16, vregs r h16 h19 h26, uregs r h9 h16]
    cases r <;> first | rfl | exact absurd rfl h1
  · rw [tmem, vx4, if_pos rfl, vx8, far _ rfl]
  · intro a h4 h8 hi
    rw [tmem, vx4, if_neg h4, vmem a (by rwa [ux8]) (by rwa [ustart]), umem']

/-- The frame's START word, word 0. -/
def startOf (s : MachineState) : Word := (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x4))

/-- Words 130-171 and the routine: build the record at END = START + 32k,
scan the k earlier records for a twin, close it and return to word 18. -/
theorem record_run (c : CodeAt im 0x4f2c front) (hc : CodeAt im 0x3c54 helperCode)
    (pc : s.pc = loc 0x4f2c 130)
    (frame : Span (s.getReg .x4) 64) (buf : Span (s.getReg .x12) 24)
    (par : Span (parentOf s) 16) (sepP : (parentOf s).toNat + 16 ≤ (endOf s).toNat)
    (deep : parentOf s ≠ s.getReg .x6) (mode : s.getReg .x7 = 0) (k : Nat)
    (ek : endOf s = startOf s + BitVec.ofNat 64 (32*k)) (small : 32*k ≤ 2^24)
    (slots : ∀ i, i ≤ k → Span (startOf s + BitVec.ofNat 64 (32*i)) 32)
    (sepS : (s.getReg .x4).toNat + 64 ≤ (startOf s).toNat) :
    ∃ t n, Steps im s (27+n) (45+n) t ∧ n ≤ 7*k + 10 ∧ t.pc = loc 0x4f2c 18 ∧
      t.getReg .x16 = endOf s + 32 ∧
      (∀ r, r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 →
        r ≠ .x19 → r ≠ .x26 → t.getReg r = s.getReg r) ∧
      t.getMem (s.getReg .x4) = replaceWord32 (s.getMem (s.getReg .x4)) 1
        ((endOf s + 32).truncate 32) ∧
      t.getMem (endOf s + 16) = replaceWord32 (replaceWord32 (s.getMem (endOf s + 16)) 0
        ((s.getReg .x17).truncate 32)) 1 ((s.getReg .x18).truncate 32) ∧
      ∀ a, a ≠ s.getReg .x4 → a ≠ endOf s → a ≠ endOf s + 8 → a ≠ endOf s + 16 →
        a ≠ endOf s + 24 → (∀ i, i < k → a ≠ startOf s + BitVec.ofNat 64 (32*i) + 24) →
        t.getMem a = s.getMem a := by
  have st : (startOf s).toNat + 32 ≤ 2^24 := by
    simpa [MEMORY_BYTES] using (slots 0 (Nat.zero_le _)).2
  have sk := (slots k (Nat.le_refl _)).2
  unfold MEMORY_BYTES at sk
  rw [slot_toNat (by omega) (by omega)] at sk
  have eN : (endOf s).toNat = (startOf s).toNat + 32*k := by
    rw [ek, slot_toNat (by omega) (by omega)]
  have rsp : Span (endOf s) 32 := by
    refine ⟨?_, by unfold MEMORY_BYTES; omega⟩
    have a0 := (slots k (Nat.le_refl _)).1
    rw [slot_toNat (by omega) (by omega)] at a0
    rw [eN]; exact a0
  have sepF : (s.getReg .x4).toNat + 64 ≤ (endOf s).toNat := by omega
  obtain ⟨u, r1, upc, u8, uregs, umem, ulink, -⟩ := build_run c pc frame buf rsp par sepP sepF
  have f2 := frame.2
  unfold MEMORY_BYTES at f2
  have away : ∀ o j : Word, o.toNat < 64 → j.toNat < 32 → s.getReg .x4 + o ≠ endOf s + j := by
    intro o j ho hj
    apply sep_ne
    · unfold MEMORY_BYTES; omega
    · unfold MEMORY_BYTES; omega
    · omega
  have z : ∀ x : Word, x + 0#64 = x := BitVec.add_zero
  have keep4 : ∀ o : Word, o.toNat < 64 → u.getMem (s.getReg .x4 + o) = s.getMem (s.getReg .x4 + o) := by
    intro o ho
    apply umem
    · have := away o 0#64 ho (by decide); rwa [z] at this
    · exact away o 8 ho (by decide)
    · exact away o 16 ho (by decide)
    · exact away o 24 ho (by decide)
  have u4 : u.getReg .x4 = s.getReg .x4 :=
    uregs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m4 : u.getMem (s.getReg .x4) = s.getMem (s.getReg .x4) := by
    have := keep4 0#64 (by decide); rwa [z] at this
  have m16 : u.getMem (s.getReg .x4 + 16#64) = s.getMem (s.getReg .x4 + 16#64) :=
    keep4 16 (by decide)
  have ustart : startOf u = startOf s := by unfold startOf; rw [u4, m4]
  have upar : parentOf u = parentOf s := by unfold parentOf; rw [u4, m16]
  have uend : endOf u = endOf s := by unfold endOf; rw [u4, m4]
  have u6 : u.getReg .x6 = s.getReg .x6 :=
    uregs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have u7 : u.getReg .x7 = s.getReg .x7 :=
    uregs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t, n, r2, hn, tpc, t16, tregs, tmem4, tframe⟩ :=
    close_run (s := u) c hc (by rw [upc]; rfl) (by rw [u4]; exact frame)
      (by rw [upar, u6]; exact deep) (by rw [u7]; exact mode) k
      (by rw [u8, ek]; unfold startOf; rw [u4, m4]) small
      (by intro i hi; have := slots i hi; unfold startOf at this; rwa [u4, m4])
      (by rw [u4, m4]; exact sepS)
  have ss : ∀ i, startOf s + BitVec.ofNat 64 (32*i) = (UnOp.ld LoadKind.wu 0).eval
      (u.getMem (u.getReg .x4)) + BitVec.ofNat 64 (32*i) := by
    intro i; rw [u4, m4]; rfl
  have t24 : (24 : Word).toNat = 24 := rfl
  have t16' : (16 : Word).toNat = 16 := rfl
  have slotNe : ∀ i, i < k → endOf s + 16 ≠ startOf s + BitVec.ofNat 64 (32*i) + 24 := by
    intro i hi e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, BitVec.toNat_add, slot_toNat (by omega) (by omega), eN,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), t24, t16'] at this
    omega
  refine ⟨t, n, r1.trans r2, hn, tpc, by rw [t16, u8], ?_, ?_, ?_, ?_⟩
  · intro r h1 h8 h9 h13 h14 h15 h16 h19 h26
    rw [tregs r h1 h9 h16 h19 h26, uregs r h8 h9 h13 h14 h15 h16 h19]
  · rw [← u4, tmem4, u4, m4, u8]
  · rw [tframe, ulink]
    · rw [u4]; intro e; apply away 0#64 16 (by decide) (by decide); rw [z]; exact e.symm
    · rw [u8]; intro e
      rw [BitVec.add_right_inj] at e; exact absurd e (by decide)
    · intro i hi; rw [← ss]; exact slotNe i hi
  · intro a h4 h0 h8 h16 h24 hi
    rw [tframe a (by rwa [u4]) (by rwa [u8]) (by intro i hi'; rw [← ss]; exact hi i hi'),
      umem a h0 h8 h16 h24]

/-! ### The leaf front: words 65-129 with two hash calls -/

/-- The leaf's triple pointer, frame word 40. -/
def tripleOf (s : MachineState) : Word :=
  (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x4 + 40#64))

/-- Outside the hash buffer [0x2000, 0x2060). -/
def Outside (a : Word) : Prop := a.toNat < 0x2000 ∨ 0x2060 ≤ a.toNat

/-- Words 65-94: load the leaf triple and the record count into the first
hash block at 0x2000. -/
theorem leaf_load (c : CodeAt im base front) (pc : s.pc = loc base 65)
    (buf : s.getReg .x10 = 0x2000) (frame : Span (s.getReg .x4) 64)
    (tri : Span (tripleOf s) 72) (high : 0x2060 ≤ (tripleOf s).toNat) :
    ∃ t, Steps im s 30 30 t ∧ t.pc = loc base 95 ∧
      (∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x17 → r ≠ .x18 → t.getReg r = s.getReg r) ∧
      ∀ a, Outside a → t.getMem a = s.getMem a := by
  have t2 := tri.2
  unfold MEMORY_BYTES at t2
  have t0 : (8192 : Word).toNat = 8192 := rfl
  have run := segment c (by decide) leafLoad (by decide) (by decide) pc (by
    simp only [Result.obligs, leafLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      buf]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | decide
      | exact span8 tri _ (by decide) (by decide)
      | exact frame.load _ (by decide) (by decide)
      | exact span8 frame _ (by decide) (by decide)
      | exact frame.1
      | (apply sep_ne <;> simp only [BitVec.toNat_ofNat, MEMORY_BYTES] <;> unfold tripleOf at * <;> omega))
  refine ⟨_, run, dest (x := 0x1078) rfl (by decide), ?_, ?_⟩
  · intro r h8 h9 h13 h17 h18
    cases r <;> first | exact absurd rfl h8 | exact absurd rfl h9 | exact absurd rfl h13 | exact absurd rfl h17 | exact absurd rfl h18 | rfl
  · intro a ha
    show memEval s leafLoad.res.st.mem a = s.getMem a
    apply memEval_frame
    intro p hp
    simp only [leafLoad.res, List.mem_cons, List.mem_nil_iff, or_false] at hp
    unfold Outside at ha
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Addr.eval, E.eval, buf] <;>
      intro e <;> rw [e] at ha <;> revert ha <;> decide

/-- Words 96-110: the second hash block, the header word and the first
hash, at 0x2000. -/
theorem leaf_pad (c : CodeAt im base front) (pc : s.pc = loc base 96)
    (buf : s.getReg .x10 = 0x2000) (inp : s.getReg .x12 = 0x2040) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = loc base 111 ∧
      (∀ r, r ≠ .x8 → r ≠ .x9 → t.getReg r = s.getReg r) ∧
      ∀ a, Outside a → t.getMem a = s.getMem a := by
  have run := segment c (by decide) leafPad (by decide) (by decide) pc (by
    simp only [Result.obligs, leafPad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      buf, inp]
    decide)
  refine ⟨_, run, dest (x := 0x103c) rfl (by decide), ?_, ?_⟩
  · intro r h8 h9
    cases r <;> first | rfl | exact absurd rfl h8 | exact absurd rfl h9
  · intro a ha
    show memEval s leafPad.res.st.mem a = s.getMem a
    apply memEval_frame
    intro p hp
    simp only [leafPad.res, List.mem_cons, List.mem_nil_iff, or_false] at hp
    unfold Outside at ha
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Addr.eval, E.eval, buf] <;>
      intro e <;> rw [e] at ha <;> revert ha <;> decide

/-- Words 112-114: a leaf record has no links; jump to the build. -/
theorem leaf_limbs (c : CodeAt im base front) (pc : s.pc = loc base 112) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = loc base 130 ∧ t.getReg .x18 = 0 ∧
      (∀ r, r ≠ .x18 → r ≠ .x19 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have run := segment c (by decide) leafLimbs (by decide) (by decide) pc trivial
  refine ⟨_, run, dest (x := 0x1048) rfl (by decide), rfl, ?_, fun a => rfl⟩
  intro r h18 h19
  cases r <;> first | rfl | exact absurd rfl h18 | exact absurd rfl h19

/-- The hash calls of the engine. -/
theorem ecall_at (c : CodeAt im base front) {i : Nat} (word : front[i]? = some 0x00000073)
    (pc : s.pc = loc base i) : fetch im s = some (.base .ECALL) :=
  (CodeAt.fetch_at c i _ word s pc).trans rfl

theorem hash_valid (buf : s.getReg .x10 = 0x2000) (len : s.getReg .x11 = 64)
    (inp : s.getReg .x12 = 0x2040) : hashArgumentsValid s = true := by
  unfold hashArgumentsValid
  rw [buf, len, inp]
  decide

theorem hash_blocks (len : s.getReg .x11 = 64) : (hashInput s).blocks = 1 := by
  unfold hashInput Query.blocks
  rw [len]
  rfl

theorem hash_frame (inp : s.getReg .x12 = 0x2040) (ans : BitVec 256) (a : Word) (ha : Outside a) :
    (writeHash s ans).getMem a = s.getMem a := by
  unfold Outside at ha
  apply Alias29.Images.Pk.writeHash_getMem_ne <;> rw [inp] <;> intro e <;> rw [e] at ha <;>
    revert ha <;> decide

/-! ### The frame reads as frame words -/

theorem endOf_word : endOf s = TopSeek.word s (s.getReg .x4) 4 := by
  unfold endOf TopSeek.word
  rw [show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl, BitVec.add_zero]
  rfl

theorem startOf_word : startOf s = TopSeek.word s (s.getReg .x4) 0 := by
  unfold startOf TopSeek.word
  rw [show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero]
  rfl

theorem parentOf_word : parentOf s = TopSeek.word s (s.getReg .x4) 20 := by
  unfold parentOf TopSeek.word
  rw [show alignToDword (BitVec.ofNat 64 20) = 16#64 from rfl]
  rfl

theorem tripleOf_word : tripleOf s = TopSeek.word s (s.getReg .x4) 40 := by
  unfold tripleOf TopSeek.word
  rw [show alignToDword (BitVec.ofNat 64 40) = 40#64 from rfl]
  rfl

theorem not_full (f : TopSeek.full s = false) :
    (TopSeek.field s 4).toNat < (TopSeek.field s 8).toNat := by
  unfold TopSeek.full at f
  simpa [BitVec.ult] using f

theorem zext_trunc {x : Word} (hx : x.toNat < 2^32) : (x.truncate 32).zeroExtend 64 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  omega

/-- After the END update of a frame, its word 4 is the new value and its
word 0 is kept. -/
theorem word_hi {s t : MachineState} {p : Word} {v : BitVec 32}
    (e : t.getMem p = replaceWord32 (s.getMem p) 1 v) :
    TopSeek.word t p 4 = v.zeroExtend 64 ∧ TopSeek.word t p 0 = TopSeek.word s p 0 := by
  unfold TopSeek.word
  rw [show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
    show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero, e,
    show byteOffset (BitVec.ofNat 64 4) / 4 = 1 from rfl,
    show byteOffset (BitVec.ofNat 64 0) / 4 = 0 from rfl,
    (WordMem.extractWord32_replaceWord32_same _ _).2,
    (WordMem.extractWord32_replaceWord32_other _ _).2]
  exact ⟨rfl, rfl⟩

/-! ### Sums over frames -/

/-- Changing one term of a sum over a range changes the sum by that term. -/
theorem range_sum_update (f g : Nat → Nat) (q : Nat) (h : ∀ j, j ≠ q → f j = g j) :
    ∀ a n, a ≤ q → q < a + n →
      ((List.range' a n).map f).sum + g q = ((List.range' a n).map g).sum + f q := by
  intro a n
  induction n generalizing a with
  | zero => intro _ hq; omega
  | succ n ih =>
    intro ha hq
    simp only [List.range'_succ, List.map_cons, List.sum_cons]
    by_cases e : a = q
    · subst e
      have rest : ((List.range' (a+1) n).map f).sum = ((List.range' (a+1) n).map g).sum := by
        congr 1
        apply List.map_congr_left
        intro j hj
        rw [List.mem_range'_1] at hj
        exact h j (by omega)
      omega
    · have := ih (a+1) (by omega) (by omega)
      rw [h a e]
      omega

/-! ### The pair path: words 115-129 -/

/-- Word 115: at the root a matched pair is offered (word 259, the HT3
offer word); below it the pair is hashed into a record of the parent. -/
theorem root_pair (c : CodeAt im base front) (pc : s.pc = loc base 115) :
    ∃ t, Steps im s 1 1 t ∧
      t.pc = loc base (if s.getReg .x4 == s.getReg .x6 then 259 else 116) ∧ Same s t := by
  have run := segment c (by decide) rootPair (by decide) (by decide) pc trivial
  exact ⟨_, run, branch (r := rootPair.res) (test := s.getReg .x4 == s.getReg .x6)
    0x1240 0x1004 rfl (by decide) (by decide), fun r => by cases r <;> rfl, fun a => rfl⟩

/-- Words 116-127: the pair hash block, the frame header and the limbs of
the two linked records x17 and x18, at 0x2000. -/
theorem pair_load (c : CodeAt im base front) (pc : s.pc = loc base 116)
    (buf : s.getReg .x10 = 0x2000) (frame : Span (s.getReg .x4) 64)
    (lo : Span (s.getReg .x17) 16) (hi : Span (s.getReg .x18) 16)
    (lo2 : 0x2060 ≤ (s.getReg .x17).toNat) (hi2 : 0x2060 ≤ (s.getReg .x18).toNat) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = loc base 128 ∧
      (∀ r, r ≠ .x8 → t.getReg r = s.getReg r) ∧ ∀ a, Outside a → t.getMem a = s.getMem a := by
  have l2 := lo.2
  have h2 := hi.2
  unfold MEMORY_BYTES at l2 h2
  have t0 : (8192 : Word).toNat = 8192 := rfl
  have run := segment c (by decide) pairLoad (by decide) (by decide) pc (by
    simp only [Result.obligs, pairLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      buf]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    all_goals first
      | decide
      | exact span8 lo _ (by decide) (by decide)
      | exact span8 hi _ (by decide) (by decide)
      | exact span8 frame _ (by decide) (by decide)
      | (apply sep_ne <;> simp only [BitVec.toNat_ofNat, MEMORY_BYTES] <;> omega))
  refine ⟨_, run, dest (x := 0x1030) rfl (by decide), ?_, ?_⟩
  · intro r h8
    cases r <;> first | exact absurd rfl h8 | rfl
  · intro a ha
    show memEval s pairLoad.res.st.mem a = s.getMem a
    apply memEval_frame
    intro p hp
    simp only [pairLoad.res, List.mem_cons, List.mem_nil_iff, or_false] at hp
    unfold Outside at ha
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Addr.eval, E.eval, buf] <;>
      intro e <;> rw [e] at ha <;> revert ha <;> decide

/-- Word 129: the shift of a pair record; on to the build. -/
theorem pair_limbs (c : CodeAt im base front) (pc : s.pc = loc base 129) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = loc base 130 ∧
      (∀ r, r ≠ .x19 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have run := segment c (by decide) pairLimbs (by decide) (by decide) pc trivial
  refine ⟨_, run, dest (x := 0x1004) rfl (by decide), ?_, fun a => rfl⟩
  intro r h19
  cases r <;> first | exact absurd rfl h19 | rfl

#print axioms finish_run
#print axioms record_run
#print axioms range_sum_update
#print axioms endOf_word
#print axioms startOf_word
#print axioms parentOf_word
#print axioms tripleOf_word
#print axioms not_full
#print axioms zext_trunc
#print axioms word_hi
#print axioms root_pair
#print axioms pair_load
#print axioms pair_limbs
#print axioms leaf_load
#print axioms leaf_pad
#print axioms leaf_limbs
#print axioms ecall_at
#print axioms hash_valid
#print axioms hash_blocks
#print axioms hash_frame
#print axioms close_run
#print axioms call_run
#print axioms helper_deep
#print axioms build_run
#print axioms twin_scan
#print axioms twin_end
#print axioms twin_lo
#print axioms twin_hi
#print axioms twin_next
#print axioms twin_mark
end Alias29.U2752.CapEngine
