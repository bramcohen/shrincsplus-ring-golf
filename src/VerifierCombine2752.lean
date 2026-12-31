import VerifierCombineStore
import VerifierCopyHigh
import Wire2752Read
namespace Alias29.U2752.Verifier.Combine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 25000
theorem fixed_at : CodeAt image 6076 combine :=
 CodeAt.sub CopyHigh.unpack_at 55 28 (by decide +kernel)
theorem path_at : CodeAt image 6364 combine :=
 CodeAt.sub CopyHigh.unpack_at 127 28 (by decide +kernel)
def fixedWidth (i : Nat) := (fixed (i+1)).getD 2 0
def pathWidth (k i : Nat) := (pathRow k).getD (4*i+2) 0
theorem fixed_width : ∀ i : Fin 143, Width (fixedWidth i.val) := by decide +kernel
theorem path_width : ∀ k : Fin 4, ∀ i : Fin 36, pathWidth k.val i.val = 104 := by
 decide +kernel
def slot (base i : Nat) := BitVec.ofNat 64 (base + 32*i)
variable {s t : MachineState} {base i n : Nat}
private theorem slot_space (hi : base + 32*n ≤ 0x6000) (align : base % 8 = 0)
  (live : i < n) : Space (slot base i) := by
 have eq : (slot base i).toNat = base + 32*i := bv_ofNat_toNat_of_lt (by omega)
 constructor
 · rw [eq]; omega
 · rw [eq, MEMORY_BYTES]; omega
private theorem edge {pc : Word} (atEdge : CodeAt image pc [branch 6 13 14 (-63)])
  (here : t.pc = pc) (d : Done s t) (live : i < n) (hi : base + 32*n ≤ 0x6000)
  (out : s.getReg .x13 = slot base i) (lim : s.getReg .x14 = slot base n) :
  Steps image t 1 1 (t.setPC (if i+1 < n then pc + (-252) else pc + 4)) := by
 have ins : fetch image t = some (.base (.BLTU .x13 .x14 (-252))) :=
  (CodeAt.fetch atEdge _ here).trans rfl
 have ptr : t.getReg .x13 = slot base (i+1) := by
  rw [d.output, out, slot, slot, Nat.mul_succ, ← Nat.add_assoc,
   BitVec.ofNat_add _ 32]
  rfl
 have test : (t.getReg .x13).ult (t.getReg .x14) = true ↔ i+1 < n := by
  rw [BitVec.ult, decide_eq_true_eq, ptr, d.regs .x14 (by decide), lim,
   slot, slot, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  omega
 refine Steps.step ins ?_ (.refl _)
 rw [classify_sound (m := .branch .ltu .x13 .x14 (-252)) rfl, Micro.exec, CmpOp.eval,
  here, if_congr test rfl rfl]
theorem fixed_run (i : Fin 143) (pc : s.pc = 6076) (w : width s = fixedWidth i.val)
  (out : s.getReg .x13 = slot 0x2000 i.val) (lim : s.getReg .x14 = slot 0x2000 143) :
  ∃ t, Steps image s (cost (fixedWidth i.val)) (cost (fixedWidth i.val)) t ∧ Done s t ∧
    Steps image t 1 1 (t.setPC (if i.val+1 < 143 then 5936 else 6192)) := by
 obtain ⟨t, r, d⟩ := run (im := image) (s := s) (pc.symm ▸ fixed_at) (w.symm ▸ fixed_width i)
  (out.symm ▸ slot_space (by decide) (by decide) i.isLt)
 rw [w] at r
 have atEdge : CodeAt image 6188 [branch 6 13 14 (-63)] :=
  CodeAt.sub CopyHigh.unpack_at 83 1 (by decide +kernel)
 have here : t.pc = 6188 := by rw [d.pc, pc]; rfl
 have next := edge (base := 0x2000) atEdge here d i.isLt (by decide) out lim
 rw [show (6188 : Word) + (-252) = 5936 from rfl, show (6188 : Word) + 4 = 6192 from rfl] at next
 exact ⟨t, r, d, next⟩
theorem path_run (k : Fin 4) (i : Fin 36) (pc : s.pc = 6364)
  (w : width s = pathWidth k.val i.val)
  (out : s.getReg .x13 = slot 0x5000 i.val) (lim : s.getReg .x14 = slot 0x5000 36) :
  ∃ t, Steps image s 17 17 t ∧ Done s t ∧
    Steps image t 1 1 (t.setPC (if i.val+1 < 36 then 6224 else 6480)) := by
 rw [path_width k i] at w
 obtain ⟨t, r, d⟩ := run (im := image) (s := s) (pc.symm ▸ path_at) (w.symm ▸ (by decide : Width 104))
  (out.symm ▸ slot_space (by decide) (by decide) i.isLt)
 rw [w] at r
 have atEdge : CodeAt image 6476 [branch 6 13 14 (-63)] :=
  CodeAt.sub CopyHigh.unpack_at 155 1 (by decide +kernel)
 have here : t.pc = 6476 := by rw [d.pc, pc]; rfl
 have next := edge (base := 0x5000) atEdge here d i.isLt (by decide) out lim
 rw [show (6476 : Word) + (-252) = 6224 from rfl, show (6476 : Word) + 4 = 6480 from rfl] at next
 exact ⟨t, r, d, next⟩
structure Digits (s : MachineState) (sig : Bytes 2752) (r pos n stride : Nat) : Prop where
 bits : width s = n
 window : 0 < n → s.getReg .x24 ++ s.getReg .x23 = sig.extractLsb' pos 128
 high : (s.getReg .x17).toNat = (sig.toNat / 256^2549 / stride) % r
theorem Done.descriptor_read (d : Done s t) {sig : Bytes 2752} {r pos stride : Nat}
  (a : Digits s sig r pos n stride) (fit : n ≤ 128 ∧ pos+n ≤ 8*2549) :
  record t (s.getReg .x13) =
   Wire.descRead r pos n (sig.toNat % 256^2549) (sig.toNat / 256^2549) stride := by
 rw [d.result, field, value, a.bits, a.high, Nat.mul_comm, Wire.descRead]
 congr 1
 by_cases zero : n = 0
 · rw [zero, low, Nat.pow_zero, Nat.mod_one, Nat.mod_one]
 have window := congrArg BitVec.toNat (a.window (by omega))
 rw [BitVec.toNat_append, Nat.or_comm, nat_lor_eq_add_of_shift (s.getReg .x23).isLt,
  BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at window
 have split : (256 : Nat)^2549 = 2^pos * (2^n * 2^(8*2549-pos-n)) := by
  rw [← Nat.pow_add, ← Nat.pow_add,
   show pos + (n + (8*2549-pos-n)) = 8*2549 by omega, Nat.pow_mul]
 rw [low, window, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 fit.1), split,
  Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
#print axioms fixed_at
#print axioms path_at
#print axioms fixed_width
#print axioms path_width
#print axioms fixed_run
#print axioms path_run
#print axioms Done.descriptor_read
end Alias29.U2752.Verifier.Combine
