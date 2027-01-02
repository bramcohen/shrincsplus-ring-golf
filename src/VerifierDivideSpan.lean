import VerifierDivideValue
import VerifierDivideTrim

/-! A complete pass through the two division sites. The same invariant
can be used on its next visit, with a different descriptor and span. -/
namespace Alias29.U2752.Verifier.FirstDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open DivideMem DivideLoop DivideRun ImageUnpack
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- x11 points at limb m, hence there are m+1 active limbs. -/
structure Active (s : MachineState) (m x : Nat) : Prop where
  bound : m ≤ 50
  low : s.getReg .x31 = addrOf 0x6000 0
  high : s.getReg .x11 = addrOf 0x6000 m
  above : ZeroAbove s 0x6000 (m+1) 51
  amount : value s (m+1) = x

def highWord (m q : Nat) := q / (2^32)^m
def nextIndex (m q : Nat) := lastIndex m (highWord m q)
def instructions (m q : Nat) := 4 + 9*(m+1) + trimCost m (highWord m q)
def cycles (m q : Nat) := 4 + 15*(m+1) + trimCost m (highWord m q)

def changed : List Reg := [.x11,.x15,.x16,.x17,.x18,.x26]

structure Divided (s t : MachineState) (m d x : Nat) (nextPC : Word := 6004) : Prop where
  pc : t.pc = nextPC
  active : Active t (nextIndex m (x/d)) (x/d)
  divisor : t.getReg .x15 = BitVec.ofNat 64 d
  cursor : t.getReg .x16 = 0x5ffc
  digit : t.getReg .x17 = BitVec.ofNat 64 (x%d)
  tested : t.getReg .x18 = BitVec.ofNat 64 (highWord m (x/d))
  zero : t.getReg .x26 = 0 ↔ x/d = 0
  regs : RegsPreserved changed s t
  frame : Frame s t
  adjacent : t.getWord32 0x60cc = s.getWord32 0x60cc

variable {s t : MachineState} {m d x q : Nat}

private theorem extend (hm : m ≤ 50) (z : ZeroAbove s 0x6000 (m+1) 51) :
    value s 51 = value s (m+1) := by
  have add : m+1+(50-m) = 51 := by omega
  have h := valB_span (2^32) s 0x6000 (m+1) (50-m) (by rw [add]; exact z)
  rw [add] at h
  exact h

theorem Active.full (a : Active s m x) : value s 51 = x := (extend a.bound a.above).trans a.amount

theorem Active.limbs (a : Active s m x) :
    memLimbs s 0x6000 51 = limbsBE (2^32) 51 x := by rw [decode, a.full]

private theorem after_trim {nextPC : Word} (hm : m ≤ 50) (low : s.getReg .x31 = addrOf 0x6000 0)
    (above : ZeroAbove s 0x6000 (m+1) 51) (v : value s (m+1) = q)
    (endState : Trimmed s t m (highWord m q) nextPC) :
    Active t (nextIndex m q) q := by
  have same : WEq t s := by
    intro a _
    rw [WordMem.getWord32_eq, WordMem.getWord32_eq, endState.mem]
  have smaller : nextIndex m q ≤ 50 := by
    unfold nextIndex lastIndex; split <;> omega
  have z : ZeroAbove t 0x6000 (nextIndex m q+1) 51 := by
    apply zero_eq same
    unfold nextIndex lastIndex
    split
    · rename_i zero
      have word : s.getWord32 (addrOf 0x6000 m) = 0 := by
        apply BitVec.eq_of_toNat_eq
        rw [top, v]
        exact zero
      cases m with
      | zero => exact above
      | succ m => exact zeroAbove_trim s 0x6000 (m+1+1) 51 (by omega) above word
    · exact above
  refine ⟨smaller, (endState.regs _ (by decide)).trans low, endState.cursor, z, ?_⟩
  rw [← extend smaller z, value_eq same le_rfl, extend hm above, v]

private theorem at_loop {p : Word} (a : Active s m x) (pc : s.pc = p)
    (read : s.getMem (s.getReg .x12) = BitVec.ofNat 64 d) :
    (prEnd s).pc = p + 16 ∧ (prEnd s).getReg .x15 = BitVec.ofNat 64 d ∧
    (prEnd s).getReg .x16 = addrOf 0x6000 m ∧ (prEnd s).getReg .x17 = 0 ∧
    (prEnd s).getReg .x31 = addrOf 0x6000 0 := by
  exact ⟨by rw [prEnd_pc, pc]; rfl, (prEnd_x15 s).trans read,
    (prEnd_x16 s).trans a.high, prEnd_x17 s,
    (prEnd_other s _ (by decide) (by decide) (by decide) (by decide)).trans a.low⟩

/-- Both occurrences of the divide block have the same charges and postcondition
relative to their entry address. The 17 words include both trim branches. -/
theorem runAt {p : Word} (site : CodeAt image p divide)
    (pc : s.pc = p) (a : Active s m x) (hd : 0 < d) (bound : d ≤ 2^28)
    (valid : accessValid (s.getReg .x12) 8 = true)
    (read : s.getMem (s.getReg .x12) = BitVec.ofNat 64 d) :
    ∃ t, Steps image s (instructions m (x/d)) (cycles m (x/d)) t ∧ Divided s t m d x (p + 68) := by
  have start : CodeAt image p prologueCode := by
    simpa using (show CodeAt image (p + 0) prologueCode from CodeAt.sub site 0 4 (by decide))
  have bodyAt : CodeAt image (p + 16) DivideLoop.loopCode := CodeAt.sub site 4 9 (by decide)
  have tailAt : CodeAt image (p + 52) trimCode := CodeAt.sub site 13 4 (by decide)
  obtain ⟨pos, r15, r16, r17, r31⟩ := at_loop a pc read
  obtain ⟨u, body, frame, here, cursor, digit, flag, words, keep⟩ :=
    loopAt bodyAt hd bound a.bound pos r15 r16 r17 r31
  have hm : m+1 ≤ 51 := Nat.succ_le_succ a.bound
  have init : WEq (prEnd s) s := fun p _ => prEnd_word s p
  obtain ⟨v, rem, zero⟩ := quotient hd bound hm ((value_eq init hm).trans a.amount) words
  have z := zero_eq words (zeroAbove_runDiv d 0x6000 (by decide) (m+1) 51 (by decide)
    (prEnd s) 0 (zero_eq init a.above))
  have low := (keep .x31 (by decide)).trans r31
  have high := (keep .x11 (by decide)).trans
    ((prEnd_other s _ (by decide) (by decide) (by decide) (by decide)).trans a.high)
  have test : (u.getWord32 (addrOf 0x6000 m)).toNat = highWord m (x/d) := by
    rw [top, v]; rfl
  obtain ⟨t, tail, done⟩ := trimAt tailAt (by rw [here, BitVec.add_assoc]; rfl) a.bound high low test
  refine ⟨t, ((prologueAt start pc valid).trans body).trans tail,
    by rw [done.pc, BitVec.add_assoc]; rfl,
    after_trim a.bound low z v done, ?_, ?_, ?_, done.top, ?_, ?_, ?_, ?_⟩
  · rw [done.regs _ (by decide), keep _ (by decide), r15]
  · rw [done.regs _ (by decide), cursor]; unfold addrOf; rfl
  · rw [done.regs _ (by decide), digit, rem]
  · rw [done.regs _ (by decide), flag, prEnd_x26, BitVec.zero_or]
    exact zero
  · intro i hi
    simp [changed] at hi
    obtain ⟨h11,h15,h16,h17,h18,h26⟩ := hi
    rw [done.regs _ (by simp [h11,h18]), keep _ (by simp [h16,h17,h18,h26]),
      prEnd_other _ _ h15 h16 h17 h26]
  · intro p hp
    rw [done.mem, frame p hp, prEnd_mem]
  · have outside := runDiv_high d 0x6000 (by decide) 51 (by decide) (m+1) (prEnd s) 0 hm
    have eq := (words _ (addr_mod4 0x6000 51 (by decide) (by decide))).trans outside
    have same : t.getWord32 0x60cc = u.getWord32 0x60cc := by
      rw [WordMem.getWord32_eq, WordMem.getWord32_eq, done.mem]
    unfold addrOf at eq
    exact same.trans (eq.trans (prEnd_word s _))

/-- The executable divide, for any legal active span and high radix at
this site. It reads the supplied word at x12 and starts the carry at zero. -/
theorem run (pc : s.pc = 5936) (a : Active s m x) (hd : 0 < d) (bound : d ≤ 2^28)
    (valid : accessValid (s.getReg .x12) 8 = true)
    (read : s.getMem (s.getReg .x12) = BitVec.ofNat 64 d) :
    ∃ t, Steps image s (instructions m (x/d)) (cycles m (x/d)) t ∧ Divided s t m d x :=
  runAt CopyHigh.divide_at pc a hd bound valid read

end Alias29.U2752.Verifier.FirstDivide
