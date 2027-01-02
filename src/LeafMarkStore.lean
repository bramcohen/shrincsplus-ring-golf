import LeafMarkCode
import WordMem

/-! The first HT3 chain retains 42 marks and each later chain retains
43, including its endpoint. The high array uses both halves of a
doubleword, so its SW is executed separately from the SD pair. -/

namespace Alias29.U2752.LeafMark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

def low (i : Nat) : Word := BitVec.ofNat 64 (0x830000 + 16*i)
def high (i : Nat) : Word := BitVec.ofNat 64 (0xe40000 + 4*i)
def index (leaf digit step : Nat) := 945*leaf + (43*digit - 1) + step
def last (digit : Nat) := if digit = 0 then 41 else 42

def Pointers (m : Mode) (s : MachineState) (i : Nat) : Prop :=
  m = .sign → s.getReg .x24 = low i ∧ s.getReg .x6 = high i

def changes : Mode → List Reg | .sign => [.x6,.x24] | .keygen => []

variable {m : Mode} {s t : MachineState} {i f d k : Nat}

theorem index_lt (hf : f < 412) (hd : d < 22) (hk : k ≤ last d) :
    index f d k < 389340 := by
  unfold index
  unfold last at hk
  split at hk <;> omega

theorem next_chain (f d : Nat) :
    index f d (last d) + 1 = index f (d+1) 0 := by
  unfold index last
  split <;> omega

theorem next_leaf (f : Nat) :
    index f 21 (last 21) + 1 = index (f+1) 0 0 := by
  rw [next_chain]
  unfold index
  omega

theorem low_nat (hi : i < 389340) : (low i).toNat = 0x830000 + 16*i :=
  Nat.mod_eq_of_lt (by omega)

theorem high_nat (hi : i < 389340) : (high i).toNat = 0xe40000 + 4*i :=
  Nat.mod_eq_of_lt (by omega)

theorem low8_nat (hi : i < 389340) : (low i + 8).toNat = 0x830000 + 16*i + 8 := by
  simp [BitVec.toNat_add, low_nat hi]
  omega

private theorem plus (base stride i : Nat) :
    BitVec.ofNat 64 (base + stride*i) + BitVec.ofNat 64 stride =
      BitVec.ofNat 64 (base + stride*(i+1)) := by
  rw [← BitVec.ofNat_add, Nat.mul_succ, Nat.add_assoc]

theorem leaf_start (m : Mode) (pc : s.pc = m.leaf)
    (lf : s.getReg .x4 = BitVec.ofNat 64 f) :
    ∃ t, Steps m.image s (if m = .sign then 10 else 2) (if m = .sign then 13 else 2) t ∧
      t.pc = m.chain ∧ t.getReg .x9 = 0 ∧ t.getReg .x28 = 0x6000 ∧
      Pointers m t (index f 0 0) ∧ RegsPreserved (.x9 :: .x20 :: .x28 :: changes m) s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  cases m with
  | keygen =>
    exact ⟨_, symRun_sound start start_at s pc (by trivial), rfl, rfl, rfl, by simp [Pointers],
      SymState.regsPreserved (st := start.res.st) (by decide) s _, fun _ => rfl⟩
  | sign =>
    refine ⟨_, symRun_sound init init_at s pc (by trivial), rfl, rfl, rfl, ?_,
      SymState.regsPreserved (st := init.res.st) (by decide) s _, fun _ => rfl⟩
    intro _
    constructor
    · change ((945#64 * s.getReg .x4) <<< (4 : Nat)) + 0x830000#64 = _
      rw [lf, BitVec.shiftLeft_eq_mul_twoPow]
      change BitVec.ofNat 64 945 * BitVec.ofNat 64 f * BitVec.ofNat 64 16 +
        BitVec.ofNat 64 0x830000 = _
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, low]
      congr 1
      unfold index
      omega
    · change ((945#64 * s.getReg .x4) <<< (2 : Nat)) + 0xe40000#64 = _
      rw [lf, BitVec.shiftLeft_eq_mul_twoPow]
      change BitVec.ofNat 64 945 * BitVec.ofNat 64 f * BitVec.ofNat 64 4 +
        BitVec.ofNat 64 0xe40000 = _
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, high]
      congr 1
      unfold index
      omega

structure Written (s t : MachineState) (i : Nat) : Prop where
  lo : t.getMem (low i) = s.getReg .x13
  mid : t.getMem (low i + 8) = s.getReg .x14
  hi : t.getWord32 (high i) = (s.getReg .x15).truncate 32
  other : ∀ j, j < 389340 → j ≠ i → t.getWord32 (high j) = s.getWord32 (high j)
  frame : ∀ a, a ≠ low i → a ≠ low i + 8 → a ≠ alignToDword (high i) → t.getMem a = s.getMem a

private theorem store (pc : s.pc = 24468) (bound : i < 389340)
    (l : s.getReg .x24 = low i) (h : s.getReg .x6 = high i) :
    ∃ t, Steps Signer.image s 5 5 t ∧ t.pc = 24488 ∧
      Pointers .sign t (i+1) ∧ RegsPreserved (changes .sign) s t ∧ Written s t i := by
  have a0 := low_nat bound
  have a8 := low8_nat bound
  have ah := high_nat bound
  have aa := alignToDword_toNat (high i)
  let u := storeLo.res.toState s
  have ok : storeLo.res.obligs s := by
    change accessValid (s.getReg .x24 + 8) 8 = true ∧ accessValid (s.getReg .x24 + 0) 8 = true
    rw [l, add_zero]
    constructor <;> apply accessValid_of_nat <;> simp [a0, MEMORY_BYTES] <;> omega
  have su : Steps Signer.image s 2 2 u :=
    symRun_sound storeLo (CodeAt.sub keep_at 0 2 (by decide)) s pc ok
  have mem (a : Word) : u.getMem a =
      if a = s.getReg .x24 + 8 then s.getReg .x14 else
      if a = s.getReg .x24 + 0 then s.getReg .x13 else s.getMem a := rfl
  simp only [l, add_zero] at mem
  let v := (u.setWord32 (high i) ((s.getReg .x15).truncate 32)).setPC 24480
  have sw : fetch Signer.image u = some (.base (.SW .x6 .x15 0)) :=
    (CodeAt.fetch_at keep_at 2 _ rfl u rfl).trans rfl
  have step : ordinaryStep u (.base (.SW .x6 .x15 0)) = some v := by
    have eq : u.getReg .x6 + signExtend12 0 = high i := by
      change s.getReg .x6 + 0 = _
      rw [h, add_zero]
    have valid : memoryArgumentsValid u (.SW .x6 .x15 0) = true := by
      change accessValid (u.getReg .x6 + signExtend12 0) 4 = true
      rw [eq]
      apply accessValid_of_nat <;> simp [ah, MEMORY_BYTES]
      omega
    simp only [ordinaryStep, if_pos valid, execInstrBr, eq]
    rfl
  have uv : Steps Signer.image u 1 1 v := .step sw step (.refl _)
  let t := inc.res.toState v
  have vt : Steps Signer.image v 2 2 t :=
    symRun_sound inc (CodeAt.sub keep_at 3 2 (by decide)) v rfl (by trivial)
  have read (a : Word) (ne : a ≠ alignToDword (high i)) : t.getMem a = u.getMem a := by
    change (u.setWord32 (high i) _).getMem a = _
    rw [setWord32_eq, MachineState.getMem_setMem_ne ne]
  refine ⟨t, (su.trans uv).trans vt, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    change s.getReg .x24 + 16 = _ ∧ s.getReg .x6 + 4 = _
    rw [l, h]
    exact ⟨plus _ _ _, plus _ _ _⟩
  · intro r hr
    cases r <;> first | rfl | exact absurd hr (by decide)
  · rw [read _ (ne_of_apply_ne BitVec.toNat (by omega)), mem, if_neg (by simp), if_pos rfl]
  · rw [read _ (ne_of_apply_ne BitVec.toNat (by omega)), mem, if_pos rfl]
  · exact getWord32_setWord32_same u _ _
  · intro j hj ne
    have bj := high_nat hj
    have aj := alignToDword_toNat (high j)
    change (u.setWord32 (high i) _).getWord32 (high j) = _
    rw [getWord32_setWord32_ne u _ _ _ (by omega) (by omega)
      (ne_of_apply_ne BitVec.toNat (by omega)), getWord32_eq, getWord32_eq, mem,
      if_neg (ne_of_apply_ne BitVec.toNat (by omega)), if_neg (ne_of_apply_ne BitVec.toNat (by omega))]
  · intro a n0 n8 nh
    rw [read _ nh, mem, if_neg n8, if_neg n0]

def leftCost (m : Mode) := if m = .sign then 5 else 0

def Effect (m : Mode) (s t : MachineState) (i : Nat) : Prop :=
  match m with
  | .keygen => ∀ a, t.getMem a = s.getMem a
  | .sign => Written s t i

private theorem save (pc : s.pc = m.mark) (bound : i < 389340) (ptr : Pointers m s i) :
    ∃ t, Steps m.image s (leftCost m) (leftCost m) t ∧ t.pc = m.test ∧
      Pointers m t (i+1) ∧ RegsPreserved (changes m) s t ∧ Effect m s t i := by
  cases m with
  | keygen =>
    exact ⟨s, .refl _, pc, by simp [Pointers], .refl _ _, fun _ => rfl⟩
  | sign =>
    exact store pc bound (ptr rfl).1 (ptr rfl).2

/-- A terminal mark branches straight to the endpoint writer. Otherwise
the next instruction decides whether the chain needs absorbing inputs. -/
theorem mark (pc : s.pc = m.mark) (hf : f < 412) (hd : d < 22) (hk : k ≤ last d)
    (step : s.getReg .x29 = BitVec.ofNat 64 k)
    (stop : s.getReg .x23 = BitVec.ofNat 64 (last d))
    (ptr : Pointers m s (index f d k)) :
    ∃ t, Steps m.image s (leftCost m + 1) (leftCost m + 1) t ∧
      t.pc = (if k = last d then m.endpoint else m.test + 4) ∧
      Pointers m t (index f d k + 1) ∧ RegsPreserved (changes m) s t ∧
      Effect m s t (index f d k) := by
  obtain ⟨u, run, pu, ptr', regs, effect⟩ := save pc (index_lt hf hd hk) ptr
  let t := u.setPC (if k = last d then m.endpoint else m.test + 4)
  have op : fetch m.image u = some (.base (.BEQ .x29 .x23 308)) :=
    ((test_at m).fetch u pu).trans rfl
  have take : ordinaryStep u (.base (.BEQ .x29 .x23 308)) = some t := by
    have a : u.getReg .x29 = BitVec.ofNat 64 k :=
      (regs .x29 (by cases m <;> decide)).trans step
    have b : u.getReg .x23 = BitVec.ofNat 64 (last d) :=
      (regs .x23 (by cases m <;> decide)).trans stop
    have cmp : BitVec.ofNat 64 k = BitVec.ofNat 64 (last d) ↔ k = last d := by
      constructor
      · intro eq
        have e := congrArg BitVec.toNat eq
        have limit : last d ≤ 42 := by unfold last; split <;> decide
        simp only [BitVec.toNat_ofNat] at e
        omega
      · exact fun e => by rw [e]
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
      a, b, pu, beq_iff_eq, cmp, t]
    split <;> cases m <;> rfl
  have ut : Steps m.image u 1 1 t := .step op take (.refl _)
  refine ⟨t, run.trans ut, rfl, ptr', ?_, ?_⟩
  · intro r h
    rw [show t.getReg r = u.getReg r from MachineState.getReg_setPC]
    exact regs r h
  · cases m with
    | keygen => exact effect
    | sign =>
      change Written s u _ at effect
      exact ⟨effect.lo, effect.mid, effect.hi, effect.other, effect.frame⟩

end Alias29.U2752.LeafMark
