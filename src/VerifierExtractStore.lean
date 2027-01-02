import VerifierExtractSteps
import VerifierExtractWindow
import VerifierCombine2752
import VerifierDivideFirst
namespace Alias29.U2752.Verifier.Extract
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ExtractRun ExtractWindow
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 25000

def cost (pos : Nat) := if pos % 64 = 0 then 10 else 18

def scratch : List Reg := [.x6,.x7,.x8,.x19,.x20,.x21,.x22,.x23,.x24]

structure Done (s t : MachineState) : Prop where
  pc : t.pc = s.pc + 72
  addr : t.getReg .x19 = aA s
  shift : t.getReg .x20 = oo s
  width : t.getReg .x21 = s.getMem (s.getReg .x12 + 16)
  modulus : t.getReg .x22 = s.getMem (s.getReg .x12 + 24)
  low : t.getReg .x23 = (pair s).1
  high : t.getReg .x24 = (pair s).2
  regs : RegsPreserved scratch s t
  mem : ∀ p, t.getMem p = s.getMem p

variable {s t : MachineState} {sig : Bytes 2752} {pos n r stride : Nat}

theorem run (code : CodeAt image s.pc extract) (a : Accessible s)
    (start : (aW s).toNat = pos) (fit : pos ≤ 8*2549) :
    ∃ t, Steps image s (cost pos) (cost pos) t ∧ Done s t := by
  obtain ⟨lo, mid, hi⟩ := aligned start fit
  have first := firstTen code a lo mid
  have test : oo s = 0#64 ↔ pos % 64 = 0 := by
    rw [← offset start]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  by_cases z : oo s = 0#64
  · rw [cost, if_pos (test.mp z)]
    refine ⟨q10 s, first, q10_taken _ z, (q10_reg _ _).trans q9_x19,
      (q10_reg _ _).trans q9_x20, (q10_reg _ _).trans q9_x21, (q10_reg _ _).trans q9_x22,
      ?_, ?_, ?_, q10_mem' _⟩
    · rw [q10_reg, q9_x23, pair, win, if_pos z]
    · rw [q10_reg, q9_x24, pair, win, if_pos z]
    · intro i other
      simp [scratch] at other
      rcases other with ⟨a,b,c,d,e,f,g,h,i⟩
      exact q10_other _ a b c d e f g h i
  · rw [cost, if_neg (mt test.mpr z)]
    refine ⟨q18 s, first.trans (lastEight code z hi), q18_pc_fall _ (q10_fall _ z),
      q18_x19, q18_x20, q18_x21, q18_x22, ?_, ?_, ?_, q18_mem _⟩
    · rw [q18_x23, pair, win, if_neg z]
    · rw [q18_x24, pair, win, if_neg z]
    · intro i other
      simp [scratch] at other
      rcases other with ⟨a,b,c,d,e,f,g,h,i⟩
      exact q18_other _ a b c d e f g h i

/-- No commitment about signature validity, the value of the high digit
or the contents of later fields is needed to load the two words. -/
theorem Done.window (d : Done s t) (buf : readBuffer s 80 2752 = sig)
    (start : (aW s).toNat = pos) (fit : pos ≤ 8*2549) :
    t.getReg .x24 ++ t.getReg .x23 = sig.extractLsb' pos 128 := by
  rw [d.low, d.high, Extract.window buf start fit]

theorem Done.digits (d : Done s t) (buf : readBuffer s 80 2752 = sig)
    (start : (aW s).toNat = pos) (fit : pos ≤ 8*2549)
    (bits : (s.getMem (s.getReg .x12 + 16)).toNat = n)
    (digit : (s.getReg .x17).toNat = sig.toNat / 256^2549 / stride % r) :
    Combine.Digits t sig r pos n stride := by
  exact ⟨by rw [Combine.width, d.width, bits], fun _ => d.window buf start fit,
    by rw [d.regs _ (by decide), digit]⟩

theorem path_at : CodeAt image 6292 extract :=
  CodeAt.sub CopyHigh.unpack_at 109 18 (by decide +kernel)

theorem fixed_run (pc : s.pc = 6004) (a : Accessible s)
    (start : (aW s).toNat = pos) (fit : pos ≤ 8*2549) :
    ∃ t, Steps image s (cost pos) (cost pos) t ∧ Done s t ∧ t.pc = 6076 := by
  obtain ⟨t, steps, endState⟩ := run (pc.symm ▸ FirstDivide.extract_at) a start fit
  exact ⟨t, steps, endState, by rw [endState.pc, pc]; rfl⟩

theorem path_run (pc : s.pc = 6292) (a : Accessible s)
    (start : (aW s).toNat = pos) (fit : pos ≤ 8*2549) :
    ∃ t, Steps image s (cost pos) (cost pos) t ∧ Done s t ∧ t.pc = 6364 := by
  obtain ⟨t, steps, endState⟩ := run (pc.symm ▸ path_at) a start fit
  exact ⟨t, steps, endState, by rw [endState.pc, pc]; rfl⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ExtractRun DivideMem
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 25000

structure Ready (s : MachineState) (sig : Bytes 2752) (r pos n stride : Nat) : Prop
    extends Accessible s where
  buf : readBuffer s 80 2752 = sig
  position : (aW s).toNat = pos
  bits : (s.getMem (s.getReg .x12 + 16)).toNat = n
  digit : (s.getReg .x17).toNat = sig.toNat / 256^2549 / stride % r

def decoded (sig : Bytes 2752) (r pos n stride : Nat) :=
  Wire.descRead r pos n (sig.toNat % 256^2549) (sig.toNat / 256^2549) stride

structure Stored (s t : MachineState) (sig : Bytes 2752) (r pos n stride : Nat) : Prop where
  record : Combine.record t (s.getReg .x13) = decoded sig r pos n stride
  modulus : t.getMem (s.getReg .x13 + 24) = s.getMem (s.getReg .x12 + 24)
  descriptor : t.getReg .x12 = s.getReg .x12 + 32
  output : t.getReg .x13 = s.getReg .x13 + 32
  regs : RegsPreserved (scratch ++ ([.x12,.x13] ++ Combine.scratch)) s t
  frame : ∀ p : Word, p.toNat < (s.getReg .x13).toNat ∨ (s.getReg .x13).toNat + 32 ≤ p.toNat →
    t.getMem p = s.getMem p

variable {s t u : MachineState} {sig : Bytes 2752} {r pos n stride : Nat}

theorem Done.stored (d : Done s t) (a : Ready s sig r pos n stride)
    (fit : n ≤ 128 ∧ pos+n ≤ 8*2549) (c : Combine.Done t u) (nextPC : Word) :
    Stored s (u.setPC nextPC) sig r pos n stride := by
  have digits := d.digits a.buf a.position (by omega) a.bits a.digit
  have out := d.regs .x13 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← out]
    exact c.descriptor_read digits fit
  · rw [MachineState.getMem_setPC, ← out, c.modulus, d.modulus]
  · rw [MachineState.getReg_setPC, c.descriptor, d.regs _ (by decide)]
  · rw [MachineState.getReg_setPC, c.output, out]
  · exact d.regs.trans c.regs (fun _ h => List.mem_append_left _ h)
      (fun _ h => List.mem_append_right _ h)
  · intro p bound
    exact (c.frame p (by rw [out]; exact bound)).trans (d.mem p)

/-- In both output ranges the next call sees the same 51 quotient
limbs and both pointers, including any leading zeros after a trim. -/
theorem Stored.active (out : Stored s t sig r pos n stride)
    (fits : (s.getReg .x13).toNat + 32 ≤ 0x6000) {m q : Nat} (a : FirstDivide.Active s m q) :
    FirstDivide.Active t m q := by
  have word (j : Nat) (hj : j < 51) :
      t.getWord32 (addrOf 0x6000 j) = s.getWord32 (addrOf 0x6000 j) := by
    rw [WordMem.getWord32_eq, WordMem.getWord32_eq, out.frame]
    right
    rw [alignToDword_toNat, addr_toNat _ _ (by omega)]
    omega
  have limbs (k : Nat) (hk : k ≤ 51) :
      memLimbs t 0x6000 k = memLimbs s 0x6000 k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [memLimbs_succ, memLimbs_succ, word k (by omega), ih (by omega)]
  refine ⟨a.bound, (out.regs _ (by decide)).trans a.low, (out.regs _ (by decide)).trans a.high,
    fun i hi hn => (word i hn).trans (a.above i hi hn), ?_⟩
  rw [FirstDivide.value, limbs _ (Nat.succ_le_succ a.bound)]
  exact a.amount

def tailCost (pos n : Nat) := cost pos + Combine.cost n + 1

/-- A fixed-field step, including its descriptor and output advances. -/
theorem fixed_step (i : Fin 143) (pc : s.pc = 6004)
    (a : Ready s sig r pos (Combine.fixedWidth i.val) stride)
    (fit : Combine.fixedWidth i.val ≤ 128 ∧ pos + Combine.fixedWidth i.val ≤ 8*2549)
    (out : s.getReg .x13 = Combine.slot 0x2000 i.val)
    (lim : s.getReg .x14 = Combine.slot 0x2000 143) :
    let k := tailCost pos (Combine.fixedWidth i.val)
    ∃ t, Steps image s k k t ∧ Stored s t sig r pos (Combine.fixedWidth i.val) stride ∧
      t.pc = if i.val+1 < 143 then 5936 else 6192 := by
  obtain ⟨u, first, d, here⟩ := fixed_run pc a.toAccessible a.position (by omega)
  obtain ⟨v, store, c, edge⟩ := Combine.fixed_run i here
    (by rw [Combine.width, d.width, a.bits])
    ((d.regs _ (by decide)).trans out) ((d.regs _ (by decide)).trans lim)
  exact ⟨_, (first.trans store).trans edge, d.stored a fit c _, rfl⟩

/-- A path-field step with a 104-bit low part in all four profiles. -/
theorem path_step (k : Fin 4) (i : Fin 36) (pc : s.pc = 6292)
    (a : Ready s sig r pos 104 stride) (fit : pos+104 ≤ 8*2549)
    (out : s.getReg .x13 = Combine.slot 0x5000 i.val)
    (lim : s.getReg .x14 = Combine.slot 0x5000 36) :
    ∃ t, Steps image s (tailCost pos 104) (tailCost pos 104) t ∧
      Stored s t sig r pos 104 stride ∧ t.pc = if i.val+1 < 36 then 6224 else 6480 := by
  obtain ⟨u, first, d, here⟩ := path_run pc a.toAccessible a.position (by omega)
  obtain ⟨v, store, c, edge⟩ := Combine.path_run k i here
    (by rw [Combine.width, d.width, a.bits, Combine.path_width])
    ((d.regs _ (by decide)).trans out) ((d.regs _ (by decide)).trans lim)
  exact ⟨_, (first.trans store).trans edge, d.stored a ⟨by decide, fit⟩ c _, rfl⟩

/-- Static sums of the tails including BLTU. These counts exclude
division and do not assume that all loop iterations have occurred. -/
theorem costs :
    ((List.range 143).map fun i => tailCost ((fixed (i+1)).getD 1 0)
      (Combine.fixedWidth i)).sum = 5058 ∧
    ∀ k : Fin 4, ((List.range 36).map fun i =>
      tailCost ((pathRow k.val).getD (4*i+1) 0) 104).sum = 1256 := by
  decide +kernel
end
end Alias29.U2752.Verifier.Extract
