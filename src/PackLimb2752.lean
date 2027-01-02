import Alias29PkArithmetic
import Alias29Query
import SignImage2752

/-! One limb of the mixed-radix accumulator from the signer packer.
The product and incoming carry fit in two words even when the inputs
use all 64 bits. Each iteration includes MUL and MULHU. -/

namespace Alias29.U2752.Signer.PackHorner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def code : List (BitVec 32) :=
  [0xf47772e3, 0x00028813, 0x00083883, 0x02788933, 0x0278b9b3,
   0x00e90a33, 0x012a3ab3, 0x01598733, 0x01483023, 0x00880813,
   0xfe8810e3, 0xf0071ce3, 0x000f8067]

theorem code_at : CodeAt image 27032 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def body := (code.drop 2).take 8
abbrev bodyRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x16))
  let e1 : E := (.bin .mulhu e0 (.reg .x7))
  let e2 : E := (.bin .mul e0 (.reg .x7))
  let e3 : E := (.bin .add e2 (.reg .x14))
  let e4 : E := (.bin .sltu e3 e2)
  ⟨⟨{ RegFile.init with r14 := (.bin .add e1 e4), r16 := (.bin .add (.reg .x16) (.c 8#64)), r17 := e0, r18 := e2, r19 := e1, r20 := e3, r21 := e4 }, [(⟨(some (.reg .x16)), 0#64⟩, e3)], [.valid ⟨(some (.reg .x16)), 0#64⟩ 8]⟩, (.c 0x69c0#64), .fuel, 8, 14⟩
theorem bodyRun : (symRun {} body 27040#64 8) = some bodyRun.res := by rfl

def clobbered : List Reg := [.x14,.x16,.x17,.x18,.x19,.x20,.x21]

abbrev w (a : Nat) := BitVec.ofNat 64 a

def low (x r c : Word) := x*r + c
def carry (x r c : Word) := rv64_mulhu x r +
  (if (low x r c).ult (x*r) then 1 else 0)

theorem carry_value (x r c : Word) :
    (low x r c).toNat + 2^64 * (carry x r c).toNat = x.toNat*r.toNat + c.toNat := by
  have prod : x.toNat*r.toNat ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul
    (Nat.le_pred_of_lt x.isLt) (Nat.le_pred_of_lt r.isLt)
  have bound := c.isLt
  simp only [carry, low, BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_add,
    BitVec.toNat_mul, Alias29.Images.Pk.rv64_mulhu_toNat]
  split <;> simp only [BitVec.reduceToNat] <;> omega

def limbs (s : MachineState) (a n : Nat) :=
  ∑ i ∈ Finset.range n, (s.getMem (w (a+8*i))).toNat * 2^(64*i)

variable {s t : MachineState} {a n : Nat}

theorem limbs_succ (s : MachineState) (a n : Nat) :
    limbs s a (n+1) = (s.getMem (w a)).toNat + 2^64 * limbs s (a+8) n := by
  rw [limbs, Finset.sum_range_succ', limbs, Nat.mul_zero, Nat.add_zero,
    pow_zero, Nat.mul_one, Nat.add_comm, Finset.mul_sum]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [show a+8*(i+1) = a+8+8*i by omega, Nat.mul_succ, pow_add]
  ring

theorem limbs_congr (ha : a+8*n ≤ 2^24)
    (h : ∀ z : Word, a ≤ z.toNat → z.toNat < a+8*n → t.getMem z = s.getMem z) :
    limbs t a n = limbs s a n := by
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  have addr : (w (a+8*i)).toNat = a+8*i := bv_ofNat_toNat_of_lt (by omega)
  rw [h _ (by omega) (by omega)]

theorem limbs_buffer (s : MachineState) (ha : a+8*n ≤ 2^24) (al : a % 8 = 0) :
    (readBuffer s a (8*n)).toNat = limbs s a n := by
  have addr : (w a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have eq := readBuffer_eq_packWords s (w a) n (by rwa [addr]) (by omega)
  rw [addr] at eq
  rw [eq, BitVec.toNat_cast, ShrincsGolfCandidate.S2795.Wire.packWords_toNat, limbs]
  simp only [w, BitVec.ofNat_add]

/-- One complete iteration, including the final conditional branch. -/
theorem limb (pc : s.pc = 27040) (ptr : s.getReg .x16 = w a)
    (al : a%8 = 0) (ok : a+8 ≤ 2^24) :
    ∃ t, Steps image s 9 15 t ∧
      t.pc = (if w (a+8) = s.getReg .x8 then 27076 else 27040) ∧
      t.getReg .x16 = w (a+8) ∧ RegsPreserved clobbered s t ∧
      (t.getMem (w a)).toNat + 2^64 * (t.getReg .x14).toNat =
        (s.getMem (w a)).toNat * (s.getReg .x7).toNat + (s.getReg .x14).toNat ∧
      ∀ z, z ≠ w a → t.getMem z = s.getMem z := by
  have valid : accessValid (s.getReg .x16 + 0#64) 8 = true := by
    rw [BitVec.add_zero, ptr]
    apply accessValid_of_nat
    · unfold MEMORY_BYTES; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact al
  have ob : bodyRun.res.obligs s := valid
  have sub : CodeAt image 27040 body := CodeAt.sub code_at 2 8 (by decide)
  have run := symRun_sound bodyRun sub s pc ob
  let u := bodyRun.res.toState s
  have next : u.getReg .x16 = w (a+8) := by
    change s.getReg .x16 + 8#64 = _
    rw [ptr, bv_ofNat_add]
  have regs : RegsPreserved clobbered s u := SymState.regsPreserved rfl s _
  have branch : Steps image u 1 1
      (u.setPC (if w (a+8) = s.getReg .x8 then 27076 else 27040)) := by
    have ins : fetch image u = some (.base (.BNE .x16 .x8 (-32))) :=
      (CodeAt.fetch_at code_at 10 _ rfl u rfl).trans rfl
    refine Steps.step ins ?_ (.refl _)
    rw [classify_sound (m := .branch .ne .x16 .x8 (-32)) rfl, Micro.exec, CmpOp.eval,
      next, regs .x8 (by decide), if_congr bne_iff_ne rfl rfl]
    rw [show u.pc = 27072 from rfl, ite_not]
    rfl
  refine ⟨_, run.trans branch, rfl, next, fun reg h => (MachineState.getReg_setPC).trans
    (regs reg h), ?_, ?_⟩
  · have cell : u.getMem (w a) = low (s.getMem (w a)) (s.getReg .x7) (s.getReg .x14) := by
      change (if w a = s.getReg .x16 + 0#64 then
        low (s.getMem (s.getReg .x16)) (s.getReg .x7) (s.getReg .x14) else s.getMem (w a)) = _
      rw [ptr, BitVec.add_zero, if_pos rfl]
    have hi : u.getReg .x14 = carry (s.getMem (w a)) (s.getReg .x7) (s.getReg .x14) := by
      rw [← ptr]
      rfl
    rw [MachineState.getMem_setPC, MachineState.getReg_setPC, cell, hi]
    exact carry_value _ _ _
  · intro z ne
    change (if z = s.getReg .x16 + 0#64 then
      low (s.getMem (s.getReg .x16)) (s.getReg .x7) (s.getReg .x14) else s.getMem z) = _
    rw [ptr, BitVec.add_zero, if_neg ne]

#print axioms limb

end Alias29.U2752.Signer.PackHorner
