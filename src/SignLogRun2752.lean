import SignLogImage2752
import Alias29RvPath
import Mathlib.Tactic.Eval
import Alias29StartBase

/-!
The 42 new words of the redesign's sign image (`SignLogImage2752`, at `0x8c70`), executed.

`check` : from `logcheck` (`0x8c70`) the run reaches `go_pay` (`0x13c0`) or `restore_target`
(`0x1220`): `restore_target` exactly when `x6 ≠ 0` or one of the `count` logged words equals
the branch key or the owner key of the current point. Only `x5, x6, x7, x21, x22` change, and
memory is unchanged.

`branch`, `owner` : from `logbranch` (`0x8cd8`) and `logowner` (`0x8ce8`) the run reaches `retry`
(`0x1450`) having appended the key of `x = mem[x2 − 2032]` (`2·(x >> 9)` and `2·x + 1`): the
count is one more, `entry count` holds the key, and no other word changes (`Appended`).

The point is `pack = x12 << 28 | x13 << 19 | x16 << 9 | (mem[4160] & 511)`. Its owner key is
`2·pack + 1` and its branch key is `2·(pack >> 9)` (`fs_owner_layout.extra`).
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.Log
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 20000

/-- The new words. -/
def code := (image.code.drop 7964).take 42

theorem code_length : code.length = 42 := by decide

theorem code_at : CodeAt image 0x8c70#64 code :=
  CodeAt.of_take (by decide) (by decide) (by rw [code_length]; decide) rfl

def pc (i : Nat) : Word := 0x8c70#64 + BitVec.ofNat 64 (4*i)
def part (i n : Nat) := (code.drop i).take n

theorem here (i n : Nat) (fits : i + n ≤ 42) : CodeAt image (pc i) (part i n) :=
  CodeAt.sub code_at i n (by rw [code_length]; exact fits)

/-- The result of a block, given that the symbolic run succeeds. -/
def res (i n : Nat) (ok : (symRun {} (part i n) (pc i) n).isSome = true) : Result :=
  (symRun {} (part i n) (pc i) n).get ok

theorem block {i n : Nat} (fits : i + n ≤ 42) (ok : (symRun {} (part i n) (pc i) n).isSome = true)
    {s : MachineState} (hp : s.pc = pc i) (obl : (res i n ok).obligs s) :
    Steps image s (res i n ok).steps (res i n ok).cycles ((res i n ok).toState s) :=
  symRun_sound (Option.some_get ok).symm (here i n fits) s hp obl

/-! ### The keys -/

def P : E := .bin .or (.bin .or (.bin .or (.bin .sll (.reg .x12) (.c 28))
  (.bin .sll (.reg .x13) (.c 19))) (.bin .sll (.reg .x16) (.c 9)))
  (.bin .and (.ld (.c 4160)) (.c 511))
def ownerE : E := .bin .or (.bin .sll P (.c 1)) (.c 1)
def branchE : E := .bin .sll (.bin .srl P (.c 9)) (.c 1)

def LOG : Word := 0x58200#64
def count (s : MachineState) : Nat := (s.getMem LOG).toNat
def entry (s : MachineState) (j : Nat) : Word := s.getMem (BitVec.ofNat 64 (0x58208 + 8*j))
def Hits (s : MachineState) (j : Nat) : Prop :=
  entry s j = branchE.eval s ∨ entry s j = ownerE.eval s
def Hit (s : MachineState) : Prop := s.getReg .x6 ≠ 0 ∨ ∃ j < count s, Hits s j

def pack (s : MachineState) : Word :=
  s.getReg .x12 <<< 28 ||| s.getReg .x13 <<< 19 ||| s.getReg .x16 <<< 9 |||
    (s.getMem 4160#64 &&& 511#64)

theorem ownerE_eval (s : MachineState) : ownerE.eval s = pack s <<< 1 ||| 1#64 := rfl
theorem branchE_eval (s : MachineState) : branchE.eval s = (pack s >>> 9) <<< 1 := rfl

/-! ### Blocks -/

theorem eq_eval (s : MachineState) (x y : E) (a b : Word) :
    (E.ite .eq x y (.c a) (.c b)).eval s = if x.eval s = y.eval s then a else b := by
  by_cases h : x.eval s = y.eval s <;> simp [E.eval, CmpOp.eval, h]

theorem ne_eval (s : MachineState) (x y : E) (a b : Word) :
    (E.ite .ne x y (.c a) (.c b)).eval s = if x.eval s = y.eval s then b else a := by
  by_cases h : x.eval s = y.eval s <;> simp [E.eval, CmpOp.eval, h]

def clob : List Reg := [.x5, .x6, .x7, .x21, .x22]

/-- logcheck: `bne x6, x0, loghit`. -/
theorem b0 (s : MachineState) (hp : s.pc = pc 0) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = (if s.getReg .x6 = 0 then pc 1 else pc 25) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ t.mem = s.mem ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h := block (i := 0) (n := 1) (by decide) (by decide) hp trivial
  refine ⟨_, h, ?_, fun r => ?_, rfl, fun _ => rfl⟩
  · simp only [Result.toState_pc]
    rw [show (res 0 1 (by decide)).pc = .ite .ne (.reg .x6) (.c 0) (.c (pc 25)) (.c (pc 1)) from rfl,
      ne_eval]
    rfl
  · cases r <;> rfl

/-- `li x5, LOG; ld x6, 0(x5); beq x6, x0, logend`. -/
theorem b1 (s : MachineState) (hp : s.pc = pc 1) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = (if count s = 0 then pc 24 else pc 5) ∧
      t.getReg .x5 = LOG ∧ t.getReg .x6 = s.getMem LOG ∧
      RegsPreserved clob s t ∧ t.mem = s.mem ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h := block (i := 1) (n := 4) (by decide) (by decide) hp trivial
  refine ⟨_, h, ?_, rfl, rfl, fun r hr => ?_, rfl, fun _ => rfl⟩
  · simp only [Result.toState_pc]
    rw [show (res 1 4 (by decide)).pc = .ite .eq (.ld (.c LOG)) (.c 0) (.c (pc 24)) (.c (pc 5))
      from rfl, eq_eval]
    have e : s.getMem LOG = 0 ↔ count s = 0 := by
      unfold count
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
    show (if s.getMem LOG = 0 then pc 24 else pc 5) = _
    by_cases z : count s = 0
    · rw [if_pos z, if_pos (e.mpr z)]
    · rw [if_neg z, if_neg (fun h => z (e.mp h))]
  · cases r <;> first | rfl | exact absurd hr (by decide)

/-- The key computation, up to `logloop`. -/
theorem b5 (s : MachineState) (hp : s.pc = pc 5) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = pc 18 ∧
      t.getReg .x7 = ownerE.eval s ∧ t.getReg .x21 = branchE.eval s ∧
      t.getReg .x5 = s.getReg .x5 ∧ t.getReg .x6 = s.getReg .x6 ∧
      RegsPreserved clob s t ∧ t.mem = s.mem ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h := block (i := 5) (n := 13) (by decide) (by decide) hp trivial
  refine ⟨_, h, rfl, rfl, rfl, rfl, rfl, fun r hr => ?_, rfl, fun _ => rfl⟩
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem valid8 (j : Nat) (small : j < 2^20) :
    accessValid (BitVec.ofNat 64 (0x58200 + 8*j) + 8#64) 8 = true := by
  have e : (BitVec.ofNat 64 (0x58200 + 8*j) + 8#64).toNat = 0x58208 + 8*j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [accessValid, rangeValid, MEMORY_BYTES, e, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem addr (j : Nat) :
    BitVec.ofNat 64 (0x58200 + 8*j) + 8#64 = BitVec.ofNat 64 (0x58208 + 8*j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `logloop: ld x22, 8(x5); beq x22, x21, loghit`. -/
theorem b18 (s : MachineState) (hp : s.pc = pc 18) (j : Nat) (small : j < 2^20)
    (x5 : s.getReg .x5 = BitVec.ofNat 64 (0x58200 + 8*j)) :
    ∃ t, Steps image s 2 2 t ∧
      t.pc = (if entry s j = s.getReg .x21 then pc 25 else pc 20) ∧
      t.getReg .x22 = entry s j ∧
      (∀ r, r ≠ .x22 → t.getReg r = s.getReg r) ∧ t.mem = s.mem ∧ (∀ a, t.getMem a = s.getMem a) := by
  have obl : (res 18 2 (by decide)).obligs s := by
    show accessValid (s.getReg .x5 + 8#64) 8 = true
    rw [x5]
    exact valid8 j small
  have h := block (i := 18) (n := 2) (by decide) (by decide) hp obl
  have ld : s.getReg .x5 + 8 = BitVec.ofNat 64 (0x58208 + 8*j) := by rw [x5]; exact addr j
  refine ⟨_, h, ?_, ?_, fun r hr => ?_, rfl, fun _ => rfl⟩
  · simp only [Result.toState_pc]
    rw [show (res 18 2 (by decide)).pc = .ite .eq (.ld (.bin .add (.reg .x5) (.c 8)))
      (.reg .x21) (.c (pc 25)) (.c (pc 20)) from rfl, eq_eval]
    show (if s.getMem (s.getReg .x5 + 8) = s.getReg .x21 then pc 25 else pc 20) = _
    rw [ld]
    rfl
  · show s.getMem (s.getReg .x5 + 8) = _
    rw [ld]; rfl
  · cases r <;> first | rfl | exact absurd rfl hr

/-- `beq x22, x7, loghit`. -/
theorem b20 (s : MachineState) (hp : s.pc = pc 20) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if s.getReg .x22 = s.getReg .x7 then pc 25 else pc 21) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ t.mem = s.mem ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h := block (i := 20) (n := 1) (by decide) (by decide) hp trivial
  refine ⟨_, h, ?_, fun r => ?_, rfl, fun _ => rfl⟩
  · simp only [Result.toState_pc]
    rw [show (res 20 1 (by decide)).pc = .ite .eq (.reg .x22) (.reg .x7) (.c (pc 25)) (.c (pc 21))
      from rfl, eq_eval]
    rfl
  · cases r <;> rfl

/-- `addi x5, x5, 8; addi x6, x6, -1; bne x6, x0, logloop`. -/
theorem b21 (s : MachineState) (hp : s.pc = pc 21) :
    ∃ t, Steps image s 3 3 t ∧
      t.pc = (if s.getReg .x6 + 0xFFFFFFFFFFFFFFFF#64 = 0 then pc 24 else pc 18) ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧ t.getReg .x6 = s.getReg .x6 + 0xFFFFFFFFFFFFFFFF#64 ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → t.getReg r = s.getReg r) ∧ t.mem = s.mem ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h := block (i := 21) (n := 3) (by decide) (by decide) hp trivial
  refine ⟨_, h, ?_, rfl, rfl, fun r h5 h6 => ?_, rfl, fun _ => rfl⟩
  · simp only [Result.toState_pc]
    rw [show (res 21 3 (by decide)).pc = .ite .ne (.bin .add (.reg .x6) (.c 0xFFFFFFFFFFFFFFFF#64))
      (.c 0) (.c (pc 18)) (.c (pc 24)) from rfl, ne_eval]
    rfl
  · cases r <;> first | exact absurd rfl h5 | exact absurd rfl h6 | rfl

/-- `logend: j go_pay`. -/
theorem b24 (s : MachineState) (hp : s.pc = pc 24) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x13c0#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧ t.mem = s.mem ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h := block (i := 24) (n := 1) (by decide) (by decide) hp trivial
  exact ⟨_, h, rfl, fun r => by cases r <;> rfl, rfl, fun _ => rfl⟩

/-- `loghit: j restore_target`. -/
theorem b25 (s : MachineState) (hp : s.pc = pc 25) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x1220#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧ t.mem = s.mem ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h := block (i := 25) (n := 1) (by decide) (by decide) hp trivial
  exact ⟨_, h, rfl, fun r => by cases r <;> rfl, rfl, fun _ => rfl⟩


/-! ### The scan -/

theorem minus_one (a : Nat) (h1 : 1 ≤ a) :
    BitVec.ofNat 64 a + 0xFFFFFFFFFFFFFFFF#64 = BitVec.ofNat 64 (a - 1) := by
  rw [BitVec.ofNat_add_ofNat, show a + 0xFFFFFFFFFFFFFFFF = (a - 1) + 2^64 by omega]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.add_mod_right]

theorem ofNat_eq_zero (a : Nat) (h : a < 2^64) : BitVec.ofNat 64 a = 0 ↔ a = 0 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt h] at this
    exact this
  · intro e; rw [e]; rfl

theorem pack_congr {u s : MachineState} (h12 : u.getReg .x12 = s.getReg .x12)
    (h13 : u.getReg .x13 = s.getReg .x13) (h16 : u.getReg .x16 = s.getReg .x16)
    (hm : ∀ a, u.getMem a = s.getMem a) : ownerE.eval u = ownerE.eval s ∧
      branchE.eval u = branchE.eval s := by
  rw [ownerE_eval, ownerE_eval, branchE_eval, branchE_eval]
  unfold pack
  rw [h12, h13, h16, hm]
  exact ⟨rfl, rfl⟩

open Classical in
/-- The loop, from `logloop` with `m = count - j` words still to compare. -/
theorem loop (s : MachineState) (small : count s < 2^20) : ∀ (m j : Nat) (u : MachineState),
    m = count s - j → j < count s → u.pc = pc 18 →
    u.getReg .x5 = BitVec.ofNat 64 (0x58200 + 8*j) →
    u.getReg .x6 = BitVec.ofNat 64 (count s - j) →
    u.getReg .x7 = ownerE.eval s → u.getReg .x21 = branchE.eval s →
    (∀ a, u.getMem a = s.getMem a) →
    ∃ t k, Steps image u k k t ∧ k ≤ 6*m + 1 ∧
      t.pc = (if ∃ i, j ≤ i ∧ i < count s ∧ Hits s i then 0x1220#64 else 0x13c0#64) ∧
      RegsPreserved clob u t ∧ t.mem = u.mem ∧ (∀ a, t.getMem a = u.getMem a) := by
  intro m
  induction m with
  | zero => intro j u hm hj; omega
  | succ m ih =>
  intro j u hm hj hp x5 x6 x7 x21 rd
  have ent : entry u j = entry s j := rd _
  obtain ⟨t1, st1, p1, x22, r1, m1, g1⟩ := b18 u hp j (by omega) x5
  by_cases e1 : entry s j = branchE.eval s
  · rw [ent, x21, if_pos e1] at p1
    obtain ⟨t, st, p, r, mm, g⟩ := b25 t1 p1
    refine ⟨t, 3, st1.trans st, by omega, ?_, fun q hq => ?_, mm.trans m1,
      fun a => (g a).trans (g1 a)⟩
    · rw [p, if_pos ⟨j, le_rfl, hj, Or.inl e1⟩]
    · rw [r, r1 q (by rintro rfl; exact hq (by decide))]
  rw [ent, x21, if_neg e1] at p1
  obtain ⟨t2, st2, p2, r2, m2, g2⟩ := b20 t1 p1
  have e22 : t1.getReg .x22 = t1.getReg .x7 ↔ entry s j = ownerE.eval s := by
    rw [x22, ent, r1 .x7 (by decide), x7]
  by_cases e2 : entry s j = ownerE.eval s
  · rw [if_pos (e22.mpr e2)] at p2
    obtain ⟨t, st, p, r, mm, g⟩ := b25 t2 p2
    refine ⟨t, 4, (st1.trans st2).trans st, by omega, ?_, fun q hq => ?_,
      (mm.trans m2).trans m1, fun a => ((g a).trans (g2 a)).trans (g1 a)⟩
    · rw [p, if_pos ⟨j, le_rfl, hj, Or.inr e2⟩]
    · rw [r, r2, r1 q (by rintro rfl; exact hq (by decide))]
  rw [if_neg (fun h => e2 (e22.mp h))] at p2
  have no : ¬ Hits s j := fun h => h.elim e1 e2
  obtain ⟨t3, st3, p3, x5', x6', r3, m3, g3⟩ := b21 t2 p2
  have x6v : t3.getReg .x6 = BitVec.ofNat 64 (count s - j - 1) := by
    rw [x6', r2, r1 .x6 (by decide), x6, minus_one _ (by omega)]
  have keep : ∀ q, q ∉ clob → t3.getReg q = u.getReg q := fun q hq => by
    rw [r3 q (by rintro rfl; exact hq (by decide)) (by rintro rfl; exact hq (by decide)), r2,
      r1 q (by rintro rfl; exact hq (by decide))]
  have st123 := (st1.trans st2).trans st3
  by_cases last : count s - j = 1
  · rw [r2, r1 .x6 (by decide), x6, minus_one _ (by omega),
      if_pos ((ofNat_eq_zero _ (by omega)).mpr (by omega))] at p3
    obtain ⟨t, st, p, r, mm, g⟩ := b24 t3 p3
    refine ⟨t, 7, st123.trans st, by omega, ?_, fun q hq => by rw [r, keep q hq],
      ((mm.trans m3).trans m2).trans m1,
      fun a => (((g a).trans (g3 a)).trans (g2 a)).trans (g1 a)⟩
    rw [p, if_neg]
    rintro ⟨i, hi1, hi2, hi⟩
    have : i = j := by omega
    subst this
    exact no hi
  · rw [r2, r1 .x6 (by decide), x6, minus_one _ (by omega),
      if_neg (fun h => last (by have := (ofNat_eq_zero _ (by omega)).mp h; omega))] at p3
    have x5v : t3.getReg .x5 = BitVec.ofNat 64 (0x58200 + 8*(j+1)) := by
      rw [x5', r2, r1 .x5 (by decide), x5, addr j]
      congr 1
      omega
    obtain ⟨t, k, st, kb, p, r, mm, g⟩ := ih (j+1) t3 (by omega) (by omega) p3 x5v
      (by rw [x6v, Nat.sub_sub])
      (by rw [r3 .x7 (by decide) (by decide), r2, r1 .x7 (by decide), x7])
      (by rw [r3 .x21 (by decide) (by decide), r2, r1 .x21 (by decide), x21])
      (fun a => ((g3 a).trans ((g2 a).trans (g1 a))).trans (rd a))
    refine ⟨t, 6 + k, (st123.trans st).of_eq rfl rfl, by omega, ?_,
      fun q hq => by rw [r q hq, keep q hq], ((mm.trans m3).trans m2).trans m1,
      fun a => (((g a).trans (g3 a)).trans (g2 a)).trans (g1 a)⟩
    rw [p]
    congr 1
    apply propext
    constructor
    · rintro ⟨i, hi1, hi2, hi⟩; exact ⟨i, by omega, hi2, hi⟩
    · rintro ⟨i, hi1, hi2, hi⟩
      refine ⟨i, ?_, hi2, hi⟩
      rcases Nat.eq_or_lt_of_le hi1 with h | h
      · subst h; exact absurd hi no
      · omega

open Classical in
/-- `logcheck`: the redesign's replay-log check. -/
theorem check (s : MachineState) (hp : s.pc = 0x8c70#64) (small : count s < 2^20) :
    ∃ t k, Steps image s k k t ∧ k ≤ 6 * count s + 20 ∧
      t.pc = (if Hit s then 0x1220#64 else 0x13c0#64) ∧
      RegsPreserved clob s t ∧ t.mem = s.mem ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t0, st0, p0, r0, m0, g0⟩ := b0 s hp
  by_cases z : s.getReg .x6 = 0
  · rw [if_pos z] at p0
    obtain ⟨t1, st1, p1, x5, x6, r1, m1, g1⟩ := b1 t0 p0
    have c0 : count t0 = count s := by unfold count; rw [g0]
    by_cases c : count s = 0
    · rw [c0, if_pos c] at p1
      obtain ⟨t, st, p, r, mm, g⟩ := b24 t1 p1
      refine ⟨t, 6, (st0.trans st1).trans st, by omega, ?_,
        fun q hq => by rw [r, r1 q hq, r0], (mm.trans m1).trans m0,
        fun a => ((g a).trans (g1 a)).trans (g0 a)⟩
      rw [p, if_neg]
      rintro (h | ⟨j, hj, _⟩)
      · exact h z
      · omega
    · rw [c0, if_neg c] at p1
      obtain ⟨t2, st2, p2, x7, x21, x5', x6', r2, m2, g2⟩ := b5 t1 p1
      have pr : ∀ q, q ∉ clob → t1.getReg q = s.getReg q := fun q hq => by rw [r1 q hq, r0]
      have rd1 : ∀ a, t1.getMem a = s.getMem a := fun a => (g1 a).trans (g0 a)
      obtain ⟨ko, kb⟩ := pack_congr (pr .x12 (by decide)) (pr .x13 (by decide))
        (pr .x16 (by decide)) rd1
      obtain ⟨t, k, st, kk, p, r, mm, g⟩ := loop s small (count s) 0 t2 (by omega) (by omega) p2
        (by rw [x5', x5]; rfl)
        (by
          rw [x6', x6, g0]
          apply BitVec.eq_of_toNat_eq
          simp only [count, Nat.sub_zero, BitVec.toNat_ofNat]
          exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm)
        (by rw [x7, ko]) (by rw [x21, kb])
        (fun a => (g2 a).trans (rd1 a))
      refine ⟨t, 18 + k, ((st0.trans st1).trans (st2.trans st)).of_eq (by omega) (by omega),
        by omega, ?_, fun q hq => by rw [r q hq, r2 q hq, pr q hq],
        ((mm.trans m2).trans m1).trans m0,
        fun a => ((g a).trans (g2 a)).trans (rd1 a)⟩
      rw [p]
      congr 1
      apply propext
      constructor
      · rintro ⟨i, _, hi, h⟩; exact Or.inr ⟨i, hi, h⟩
      · rintro (h | ⟨i, hi, h⟩)
        · exact absurd z h
        · exact ⟨i, Nat.zero_le _, hi, h⟩
  · rw [if_neg z] at p0
    obtain ⟨t, st, p, r, mm, g⟩ := b25 t0 p0
    refine ⟨t, 2, st0.trans st, by omega, ?_, fun q _ => by rw [r, r0], mm.trans m0,
      fun a => (g a).trans (g0 a)⟩
    rw [p, if_pos (show Hit s from Or.inl z)]


/-! ### The append -/

/-- The new log slot. -/
def slotE : E := .bin .sll (.bin .add (.ld (.c LOG)) (.c 1)) (.c 3)
def slotA : Addr := ⟨some slotE, LOG⟩

theorem slot (s : MachineState) :
    slotA.eval s = BitVec.ofNat 64 (0x58208 + 8 * count s) := by
  show (s.getMem LOG + 1) <<< 3 + LOG = _
  have hc : (s.getMem LOG).toNat = count s := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hc]
  have : (1 : Word).toNat = 1 := rfl
  have l : (LOG).toNat = 0x58200 := rfl
  rw [this, l]
  omega

/-- `logput: li x5, LOG; ld x6, 0(x5); addi x6, x6, 1; sd x6, 0(x5); slli x6, x6, 3;
add x5, x5, x6; sd x7, 0(x5); j retry`. -/
theorem b33 (s : MachineState) (hp : s.pc = pc 33) (small : count s < 2^20) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = 0x1450#64 ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = if a = BitVec.ofNat 64 (0x58208 + 8 * count s) then s.getReg .x7
        else if a = LOG then s.getMem LOG + 1 else s.getMem a) := by
  have obl : (res 33 9 (by decide)).obligs s := by
    show accessValid (slotA.eval s) 8 = true
    rw [slot s]
    have e : (BitVec.ofNat 64 (0x58208 + 8 * count s)).toNat = 0x58208 + 8 * count s := by
      simp only [BitVec.toNat_ofNat]; omega
    simp only [accessValid, rangeValid, MEMORY_BYTES, e, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have h := block (i := 33) (n := 9) (by decide) (by decide) hp obl
  refine ⟨_, h, rfl, fun r h5 h6 => ?_, fun a => ?_⟩
  · cases r <;> first | exact absurd rfl h5 | exact absurd rfl h6 | rfl
  · rw [Result.toState_getMem, show (res 33 9 (by decide)).st.mem =
      [(slotA, .reg .x7), (⟨none, LOG⟩, .bin .add (.ld (.c LOG)) (.c 1))] from rfl,
      memEval_cons, memEval_cons, memEval_nil, slot s]
    rfl

/-- `logbranch: ld x7, -2032(x2); srli x7, x7, 9; slli x7, x7, 1; j logput`. -/
theorem b26 (s : MachineState) (hp : s.pc = pc 26)
    (sp : accessValid (s.getReg .x2 + 0xFFFFFFFFFFFFF810#64) 8 = true) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = pc 33 ∧
      t.getReg .x7 = (s.getMem (s.getReg .x2 + 0xFFFFFFFFFFFFF810#64) >>> 9) <<< 1 ∧
      (∀ r, r ≠ .x7 → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h := block (i := 26) (n := 4) (by decide) (by decide) hp sp
  exact ⟨_, h, rfl, rfl, fun r h7 => by cases r <;> first | exact absurd rfl h7 | rfl,
    fun _ => rfl⟩

/-- `logowner: ld x7, -2032(x2); slli x7, x7, 1; ori x7, x7, 1` (then `logput`). -/
theorem b30 (s : MachineState) (hp : s.pc = pc 30)
    (sp : accessValid (s.getReg .x2 + 0xFFFFFFFFFFFFF810#64) 8 = true) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = pc 33 ∧
      t.getReg .x7 = s.getMem (s.getReg .x2 + 0xFFFFFFFFFFFFF810#64) <<< 1 ||| 1#64 ∧
      (∀ r, r ≠ .x7 → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h := block (i := 30) (n := 3) (by decide) (by decide) hp sp
  exact ⟨_, h, rfl, rfl, fun r h7 => by cases r <;> first | exact absurd rfl h7 | rfl,
    fun _ => rfl⟩

/-- What an append leaves: the count is one more, the new slot holds `key`, and every other
word, the earlier log entries included, is unchanged. -/
structure Appended (s t : MachineState) (key : Word) : Prop where
  pc : t.pc = 0x1450#64
  regs : RegsPreserved [.x5, .x6, .x7] s t
  size : count t = count s + 1
  new : entry t (count s) = key
  old : ∀ a, a ≠ LOG → a ≠ BitVec.ofNat 64 (0x58208 + 8 * count s) → t.getMem a = s.getMem a

theorem appended {s u t : MachineState} (small : count s < 2^20) (key : Word)
    (hm : ∀ a, u.getMem a = s.getMem a) (x7 : u.getReg .x7 = key)
    (r1 : ∀ r, r ≠ .x7 → u.getReg r = s.getReg r)
    (r2 : ∀ r, r ≠ .x5 → r ≠ .x6 → t.getReg r = u.getReg r) (pc : t.pc = 0x1450#64)
    (mem : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (0x58208 + 8 * count u) then u.getReg .x7
        else if a = LOG then u.getMem LOG + 1 else u.getMem a) : Appended s t key := by
  have cu : count u = count s := by unfold count; rw [hm]
  rw [cu] at mem
  have ne : LOG ≠ BitVec.ofNat 64 (0x58208 + 8 * count s) := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    have l : (LOG).toNat = 0x58200 := rfl
    rw [l] at this
    omega
  refine ⟨pc, fun r hr => ?_, ?_, ?_, fun a h1 h2 => ?_⟩
  · rw [r2 r (fun h => hr (by rw [h]; decide)) (fun h => hr (by rw [h]; decide)),
      r1 r (fun h => hr (by rw [h]; decide))]
  · unfold count
    rw [mem, if_neg ne, if_pos rfl, hm]
    have : (s.getMem LOG).toNat = count s := rfl
    rw [BitVec.toNat_add, this]
    have : (1 : Word).toNat = 1 := rfl
    rw [this]
    omega
  · unfold entry; rw [mem, if_pos rfl, x7]
  · rw [mem, if_neg h2, if_neg h1, hm]

/-- `logbranch`: append the branch key `2·(x >> 9)` of `x = mem[x2 − 2032]`. -/
theorem branch (s : MachineState) (hp : s.pc = pc 26) (small : count s < 2^20)
    (sp : accessValid (s.getReg .x2 + 0xFFFFFFFFFFFFF810#64) 8 = true) :
    ∃ t, Steps image s 13 13 t ∧
      Appended s t ((s.getMem (s.getReg .x2 + 0xFFFFFFFFFFFFF810#64) >>> 9) <<< 1) := by
  obtain ⟨u, st1, p1, x7, r1, m1⟩ := b26 s hp sp
  have cu : count u = count s := by unfold count; rw [m1]
  obtain ⟨t, st2, p2, r2, m2⟩ := b33 u p1 (by rw [cu]; exact small)
  exact ⟨t, st1.trans st2, appended small _ m1 x7 r1 r2 p2 m2⟩

/-- `logowner`: append the owner key `2·x + 1` of `x = mem[x2 − 2032]`. -/
theorem owner (s : MachineState) (hp : s.pc = pc 30) (small : count s < 2^20)
    (sp : accessValid (s.getReg .x2 + 0xFFFFFFFFFFFFF810#64) 8 = true) :
    ∃ t, Steps image s 12 12 t ∧
      Appended s t (s.getMem (s.getReg .x2 + 0xFFFFFFFFFFFFF810#64) <<< 1 ||| 1#64) := by
  obtain ⟨u, st1, p1, x7, r1, m1⟩ := b30 s hp sp
  have cu : count u = count s := by unfold count; rw [m1]
  obtain ⟨t, st2, p2, r2, m2⟩ := b33 u p1 (by rw [cu]; exact small)
  exact ⟨t, st1.trans st2, appended small _ m1 x7 r1 r2 p2 m2⟩

#print axioms branch
#print axioms owner
#print axioms loop
#print axioms check
#print axioms b0
#print axioms b1
#print axioms b5
#print axioms b18
#print axioms b20
#print axioms b21
#print axioms b24
#print axioms b25

end Alias29.U2752.SignerLog.Log
