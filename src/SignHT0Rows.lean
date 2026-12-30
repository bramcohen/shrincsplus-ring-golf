import SignImage2752
import Alias29Reloc

/-! Each pair visit in the HT offer screens has a threshold, a branch
to the next digit and an OR into x14. Check the three instructions once
for each possible immediate, so the straight-line rows share a proof. -/
namespace Alias29.U2752.Signer.HT0Screen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000

section

def word (n : Nat) : Word := BitVec.ofNat 64 n
def digit (s : MachineState) (i : Nat) := s.getMem (word (0x42000+8*i))

variable {s t u : MachineState} {pc : Word} {n j b : Nat}

theorem nat_word (h : n < 2^64) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem add_word (i j : Nat) : word (i+j) = word i + word j := BitVec.ofNat_add ..

structure Keeps (s t : MachineState) : Prop where
  link : t.getReg .x1 = s.getReg .x1
  base : t.getReg .x2 = s.getReg .x2
  ptr : t.getReg .x13 = s.getReg .x13
  mem : ∀ a, t.getMem a = s.getMem a

theorem Keeps.trans (a : Keeps s t) (b : Keeps t u) : Keeps s u :=
  ⟨b.link.trans a.link, b.base.trans a.base, b.ptr.trans a.ptr, fun x => (b.mem x).trans (a.mem x)⟩

def test (j : Nat) := BitVec.ofNat 32 (0x33393 + (j+1)*2^20)
def skip (n : Nat) : BitVec 32 :=
  ([0x39463,0x39a63,0x2039063,0x2039663,0x2039c63,0x4039263,
    0x4039863,0x4039e63,0x6039463,0x6039a63][n]?).getD 0
def setBit (b : Nat) := BitVec.ofNat 32 (0x76713 + 2^b*2^20)
def load (n : Nat) := BitVec.ofNat 32 (0x6b303 + (0xfb8+8*n)*2^20)
def imm (n : Nat) := BitVec.ofNat 12 n
def off (n : Nat) := BitVec.ofNat 13 (8+12*n)

private theorem test_op (h : j < 10) :
    decodeInstruction (test j) = some (.base (.SLTIU .x7 .x6 (imm (j+1)))) ∧
    signExtend12 (imm (j+1)) = word (j+1) := by
  interval_cases j <;> exact ⟨rfl, rfl⟩

private theorem skip_op (h : n < 10) :
    decodeInstruction (skip n) = some (.base (.BNE .x7 .x0 (off n))) ∧
    signExtend13 (off n) = word (8+12*n) := by
  interval_cases n <;> exact ⟨rfl, rfl⟩

private theorem set_op (h : b < 10) :
    decodeInstruction (setBit b) = some (.base (.ORI .x14 .x14 (imm (2^b)))) ∧
    signExtend12 (imm (2^b)) = word (2^b) := by
  interval_cases b <;> exact ⟨rfl, rfl⟩

private theorem load_op {extra : Nat} (he : extra ≤ 1) (h : n < 9) :
    decodeInstruction (load n) = some (.base (.LD .x6 .x13 (imm (0xfb8+8*n)))) ∧
    word (0x420a8+8*extra) + signExtend12 (imm (0xfb8+8*n)) = word (0x42000+8*(12+n+extra)) ∧
    accessValid (word (0x42000+8*(12+n+extra))) 8 = true := by
  interval_cases extra <;> interval_cases n <;> exact ⟨rfl, rfl, rfl⟩

variable {rest : List (BitVec 32)}

private theorem read_digit_at {im : Image} {extra : Nat} (he : extra ≤ 1) (atPC : s.pc = pc)
    (ptr : s.getReg .x13 = word (0x420a8+8*extra)) (hn : n < 9)
    (code : CodeAt im pc (load n :: rest)) :
    Steps im s 1 1 ((s.setReg .x6 (digit s (12+n+extra))).setPC (pc+4)) := by
  obtain ⟨op, addr, ok⟩ := load_op he hn
  have step : ordinaryStep s (.base (.LD .x6 .x13 (imm (0xfb8+8*n)))) =
      some ((s.setReg .x6 (digit s (12+n+extra))).setPC (pc+4)) := by
    rw [classify_sound (m := .load .d .x6 .x13 (signExtend12 (imm (0xfb8+8*n)))) rfl,
      Micro.exec, ptr, addr, LoadKind.width, if_pos ok, atPC]
    rfl
  exact .step ((code.fetch s atPC).trans op) step (.refl _)

theorem read_digit (atPC : s.pc = pc) (ptr : s.getReg .x13 = 0x420a8) (hn : n < 9)
    (code : CodeAt image pc (load n :: rest)) :
    Steps image s 1 1 ((s.setReg .x6 (digit s (12+n))).setPC (pc+4)) :=
  read_digit_at (extra := 0) (by decide) atPC ptr hn code

def tested (s : MachineState) (pc : Word) (j n : Nat) :=
  if (s.getReg .x6).toNat < j+1 then
    (s.setReg .x7 1).setPC (pc+4+word (8+12*n))
  else (s.setReg .x7 0).setPC (pc+4+4)

private theorem test_digit_full {im : Image} (atPC : s.pc = pc) (hj : j < 10) (hn : n < 10)
    (code : CodeAt im pc (test j :: skip n :: rest)) :
    Steps im s 2 2 (tested s pc j n) := by
  obtain ⟨op1, ext1⟩ := test_op hj
  obtain ⟨op2, ext2⟩ := skip_op hn
  let v := (s.setReg .x7 (if (s.getReg .x6).toNat < j+1 then 1 else 0)).setPC (pc+4)
  have lt : ordinaryStep s (.base (.SLTIU .x7 .x6 (imm (j+1)))) = some v := by
    rw [classify_sound (m := .alu .x7 .sltu (.reg .x6) (.imm (signExtend12 (imm (j+1))))) rfl,
      Micro.exec, ext1, atPC]
    change some ((s.setReg .x7 (if BitVec.ult (s.getReg .x6) (word (j+1)) then 1 else 0)).setPC _) = _
    simp only [BitVec.ult, decide_eq_true_eq, nat_word (n := j+1) (by omega), v]
  have br : ordinaryStep v (.base (.BNE .x7 .x0 (off n))) = some (tested s pc j n) := by
    rw [classify_sound (m := .branch .ne .x7 .x0 (signExtend13 (off n))) rfl,
      Micro.exec, ext2]
    unfold v tested
    split <;> rfl
  exact .step ((code.fetch s atPC).trans op1) lt
    (.step ((code.tail.fetch v rfl).trans op2) br (.refl _))

theorem test_digit (atPC : s.pc = pc) (hj : j < 9) (hn : n < 9)
    (code : CodeAt image pc (test j :: skip n :: rest)) :
    Steps image s 2 2 (tested s pc j n) :=
  test_digit_full atPC (by omega) (by omega) code

private theorem record_visit_full {im : Image} (atPC : s.pc = pc) (hb : b < 10)
    (code : CodeAt im pc (setBit b :: rest)) :
    Steps im s 1 1 ((s.setReg .x14 (s.getReg .x14 ||| word (2^b))).setPC (pc+4)) := by
  obtain ⟨op, ext⟩ := set_op hb
  have step : ordinaryStep s (.base (.ORI .x14 .x14 (imm (2^b)))) =
      some ((s.setReg .x14 (s.getReg .x14 ||| word (2^b))).setPC (pc+4)) := by
    rw [classify_sound (m := .alu .x14 .or (.reg .x14) (.imm (signExtend12 (imm (2^b))))) rfl,
      Micro.exec, ext, atPC]
    rfl
  exact .step ((code.fetch s atPC).trans op) step (.refl _)

theorem record_visit (atPC : s.pc = pc) (hb : b < 9)
    (code : CodeAt image pc (setBit b :: rest)) :
    Steps image s 1 1 ((s.setReg .x14 (s.getReg .x14 ||| word (2^b))).setPC (pc+4)) :=
  record_visit_full atPC (by omega) code

end

/-! Check the complete nine-row pair mask for HT0. Each ordered row
is visited up to the digit stored at index 12 through 20. -/

abbrev Row := List Nat

def rows : List Row :=
  [[0,1,2,3,4,5], [2,3,4,5,0,1], [3,4,5,0,1,2], [5,0,1,2,3,4],
   [6,7,1,2,3,4,5,0], [7,6,4,5,0,1,2,3], [8,6,7,0,1,2,3,4,5],
   [8,7,6,2,3,4,5,0,1], [8,6,7,4,5,0,1,2,3]]

def visits (d j : Nat) (m : Word) : Row → Word
  | [] => m
  | b :: bs => if d < j+1 then m else visits d (j+1) (m ||| word (2^b)) bs

def visitCost (d j : Nat) : Row → Nat
  | [] => 0
  | _ :: bs => if d < j+1 then 2 else 3 + visitCost d (j+1) bs

def rowCode (j : Nat) : Row → List (BitVec 32)
  | [] => []
  | b :: bs => test j :: skip bs.length :: setBit b :: rowCode (j+1) bs

def mask (d : Nat → Nat) (n : Nat) (m : Word) : List Row → Word
  | [] => m
  | bs :: rs => mask d (n+1) (visits (d (12+n)) 0 m bs) rs

def price (d : Nat → Nat) (n : Nat) : List Row → Nat
  | [] => 0
  | bs :: rs => (1 + visitCost (d (12+n)) 0 bs) + price d (n+1) rs

def tableCode (n : Nat) : List Row → List (BitVec 32)
  | [] => []
  | bs :: rs => load n :: (rowCode 0 bs ++ tableCode (n+1) rs)

def digits (s : MachineState) (i : Nat) := (digit s i).toNat

variable {s t : MachineState} {pc m : Word} {j n : Nat} {bs : Row}
  {rest : List (BitVec 32)} {rs : List Row}

theorem row_length (j : Nat) (bs : Row) : (rowCode j bs).length = 3*bs.length := by
  induction bs generalizing j with
  | nil => simp [rowCode]
  | cons b bs ih => simp [rowCode, ih, Nat.mul_succ]

private theorem pc_three (pc : Word) (n : Nat) :
    pc + 4 + 4 + 4 + word (12*n) = pc + word (12*(n+1)) := by
  rw [Nat.mul_succ, Nat.add_comm (12*n), add_word, ← BitVec.add_assoc]
  rw [show word 12 = (4 : Word)+4+4 from rfl]
  simp only [BitVec.add_assoc]

private theorem pc_skip (pc : Word) (n : Nat) :
    pc + 4 + word (8+12*n) = pc + word (12*(n+1)) := by
  rw [add_word, ← BitVec.add_assoc, Nat.mul_succ, Nat.add_comm (12*n), add_word,
    ← BitVec.add_assoc, BitVec.add_assoc pc 4]
  rfl

private theorem row_run {im : Image} (atPC : s.pc = pc)
    (code : CodeAt im pc (rowCode j bs ++ rest))
    (len : j + bs.length ≤ 10) (bounds : ∀ b ∈ bs, b < 10) :
    ∃ t, Steps im s (visitCost (s.getReg .x6).toNat j bs)
        (visitCost (s.getReg .x6).toNat j bs) t ∧
      t.pc = pc + word (12*bs.length) ∧ Keeps s t ∧
      t.getReg .x14 = visits (s.getReg .x6).toNat j (s.getReg .x14) bs := by
  induction bs generalizing j pc s with
  | nil =>
    exact ⟨s, .refl _, by rw [atPC]; exact (BitVec.add_zero _).symm, ⟨rfl,rfl,rfl,fun _ => rfl⟩, rfl⟩
  | cons b bs ih =>
    simp only [List.length_cons] at len
    simp only [rowCode, List.cons_append] at code
    have first := test_digit_full atPC (by omega : j < 10) (by omega : bs.length < 10) code
    simp only [tested, visitCost, visits, List.length_cons] at first ⊢
    by_cases low : (s.getReg .x6).toNat < j+1
    · simp only [if_pos low] at first ⊢
      exact ⟨_,first,pc_skip pc bs.length,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl⟩
    · simp only [if_neg low] at first ⊢
      let v := (s.setReg .x7 0).setPC (pc+4+4)
      have step := first.trans (record_visit_full (s := v) rfl (bounds b (by simp)) code.tail.tail)
      let u := (v.setReg .x14 (v.getReg .x14 ||| word (2^b))).setPC (pc+4+4+4)
      obtain ⟨t,r,atEnd,same,value⟩ := ih (s := u) (pc := pc+4+4+4)
        (j := j+1) (by rfl) code.tail.tail.tail (by omega) (fun i h => bounds i (by simp [h]))
      exact ⟨t,step.trans r,atEnd.trans (pc_three pc bs.length),
        ⟨same.link,same.base,same.ptr,same.mem⟩,value⟩

private theorem pc_row (pc : Word) (n k : Nat) :
    pc + 4 + word (12*n) + word (4*k) = pc + word (4*(3*n+k+1)) := by
  rw [show 4*(3*n+k+1) = 4 + 12*n + 4*k by omega, add_word, add_word]
  simp only [BitVec.add_assoc]
  rfl

/-- The shared nine loads begin at digit 12 for HT0 and HT2, digit 13 for HT1 and HT3. -/
theorem table_run_in {im : Image} {extra : Nat} (he : extra ≤ 1) (atPC : s.pc = pc)
    (ptr : s.getReg .x13 = word (0x420a8+8*extra))
    (code : CodeAt im pc (tableCode n rs)) (len : n + rs.length ≤ 9)
    (bounds : ∀ bs ∈ rs, bs.length ≤ 10 ∧ ∀ b ∈ bs, b < 10) :
    ∃ t, Steps im s (price (fun i => digits s (i+extra)) n rs) (price (fun i => digits s (i+extra)) n rs) t ∧
      t.pc = pc + word (4*(tableCode n rs).length) ∧ Keeps s t ∧
      t.getReg .x14 = mask (fun i => digits s (i+extra)) n (s.getReg .x14) rs := by
  induction rs generalizing n s pc with
  | nil =>
    exact ⟨s, .refl _, by rw [atPC]; exact (BitVec.add_zero _).symm, ⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl⟩
  | cons bs rs ih =>
    simp only [List.length_cons] at len
    rw [tableCode] at code
    obtain ⟨size, valid⟩ := bounds bs (by simp)
    have ld := read_digit_at he atPC ptr (by omega : n < 9) code
    let v := (s.setReg .x6 (digit s (12+n+extra))).setPC (pc+4)
    obtain ⟨u,a,endPC,same,out⟩ := row_run (s := v) rfl code.tail (by omega) valid
    have nextCode := CodeAt.sub code.tail (rowCode 0 bs).length (tableCode (n+1) rs).length
      (by rw [List.length_append])
    rw [List.drop_left, List.take_length, row_length, show 4*(3*bs.length) = 12*bs.length by omega]
      at nextCode
    have eq : digits u = digits s := by
      funext i
      unfold digits digit
      rw [same.mem]
      rfl
    obtain ⟨t,r,atEnd,keep,value⟩ := ih (n := n+1) endPC (same.ptr.trans ptr) nextCode
      (by omega) (fun z h => bounds z (by simp [h]))
    rw [eq] at r value
    rw [out] at value
    have k := same.trans keep
    refine ⟨t,(ld.trans a).trans r,?_,⟨k.link,k.base,k.ptr,k.mem⟩,value⟩
    rw [tableCode, List.length_cons, List.length_append, row_length]
    exact atEnd.trans (pc_row pc _ _)

theorem table_run_at {extra : Nat} (he : extra ≤ 1) (atPC : s.pc = pc)
    (ptr : s.getReg .x13 = word (0x420a8+8*extra))
    (code : CodeAt image pc (tableCode n rs)) (len : n + rs.length ≤ 9)
    (bounds : ∀ bs ∈ rs, bs.length ≤ 10 ∧ ∀ b ∈ bs, b < 10) :
    ∃ t, Steps image s (price (fun i => digits s (i+extra)) n rs) (price (fun i => digits s (i+extra)) n rs) t ∧
      t.pc = pc + word (4*(tableCode n rs).length) ∧ Keeps s t ∧
      t.getReg .x14 = mask (fun i => digits s (i+extra)) n (s.getReg .x14) rs :=
  table_run_in he atPC ptr code len bounds

theorem table_run (atPC : s.pc = pc) (ptr : s.getReg .x13 = 0x420a8)
    (code : CodeAt image pc (tableCode n rs)) (len : n + rs.length ≤ 9)
    (bounds : ∀ bs ∈ rs, bs.length ≤ 9 ∧ ∀ b ∈ bs, b < 9) :
    ∃ t, Steps image s (price (digits s) n rs) (price (digits s) n rs) t ∧
      t.pc = pc + word (4*(tableCode n rs).length) ∧ Keeps s t ∧
      t.getReg .x14 = mask (digits s) n (s.getReg .x14) rs :=
  table_run_at (extra := 0) (by decide) atPC ptr code len fun b h =>
    ⟨Nat.le_succ_of_le (bounds b h).1,
      fun x hx => Nat.lt_succ_of_lt ((bounds b h).2 x hx)⟩

theorem price_le (d : Nat → Nat) (n : Nat) (rs : List Row) :
    price d n rs ≤ (tableCode n rs).length := by
  have row_le (k j : Nat) (bs : Row) : visitCost k j bs ≤ (rowCode j bs).length := by
    induction bs generalizing j with
    | nil => exact le_rfl
    | cons b bs ih =>
      simp only [rowCode, List.length_cons, visitCost]
      have := ih (j+1)
      split <;> omega
  induction rs generalizing n with
  | nil => exact le_rfl
  | cons bs rs ih =>
    simp only [price, tableCode, List.length_cons, List.length_append]
    have rest_le := ih (n+1)
    have one_le := row_le (d (12+n)) 0 bs
    omega

theorem rows_at : CodeAt image 0x22d4 (tableCode 0 rows) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pairs (atPC : s.pc = 0x22d4) (ptr : s.getReg .x13 = 0x420a8)
    (init : s.getReg .x14 = 0) :
    ∃ t, Steps image s (price (digits s) 0 rows) (price (digits s) 0 rows) t ∧
      t.pc = 0x261c ∧ Keeps s t ∧ t.getReg .x14 = mask (digits s) 0 0 rows := by
  rw [← init]
  exact table_run atPC ptr rows_at (by decide) (by decide)

#print axioms pairs
end Alias29.U2752.Signer.HT0Screen
