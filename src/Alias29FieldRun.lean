import Alias29FieldBlocks
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}

theorem validHalf (a w t d : Word) (hw : w ≠ 0#64) (h : t.toNat + d.toNat + 2*w.toNat ≤ 16777216)
    (he : t.toNat%2 = 0) (hd : d.toNat%2 = 0) :
    accessValid ((rv64_remu a w <<< (1 : Nat)) + t + d) 2 = true := by
  unfold accessValid rangeValid
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hs : (rv64_remu a w).toNat < w.toNat := by
    rw [rv64_remu, if_neg (by simpa using hw),BitVec.toNat_umod]
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h;exact hw (BitVec.eq_of_toNat_eq h)))
  generalize (rv64_remu a w).toNat = n at *
  rw [Nat.mod_eq_of_lt (show n*2^1 < 2^64 by omega),
      Nat.mod_eq_of_lt (show n*2^1+t.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (show n*2^1+t.toNat+d.toNat < 2^64 by omega)]
  change n*2+t.toNat+d.toNat+2 ≤ 16777216 ∧ (n*2+t.toNat+d.toNat)%2=0
  omega

theorem nextPC (s : MachineState) (off : Word) (i : Nat) (h : s.pc = pc base i) :
    (readHalf s off).pc = pc base (i+1) := by
  change s.pc + 4 = _
  rw [h,pc,pc,BitVec.add_assoc,Nat.mul_add,BitVec.ofNat_add];rfl
def st0 (base : Word) (s : MachineState) := readHalf (post base 0 b0.res s) 0
theorem block0 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 0) :
    Steps im s 52 61 (st0 base s) := by
  have ho : b0.res.obligs s := by
    exact True.intro
  have hs := run0 code s hp ho
  refine hs.trans (half0 code _ (jump0 base s) ?_)
  exact validHalf _ 255#64 16760832#64 0 (by decide) (by decide) (by decide) (by decide)
def st1 (base : Word) (s : MachineState) := readHalf (post base 52 b1.res s) 510
theorem block1 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 52) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 255#64) (h17 : s.getReg .x17 = 16760832#64) :
    Steps im s 16 22 (st1 base s) := by
  have ho : b1.res.obligs s := by
    simp only [Result.obligs,b1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]
    decide
  have hs := run1 code s hp ho
  refine hs.trans (half1 code _ (jump1 base s) ?_)
  change accessValid ((rv64_remu (s.getReg .x15) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) + 510) 2 = true
  rw [h6,h17]
  exact validHalf _ 255#64 16760832#64 510 (by decide) (by decide) (by decide) (by decide)
def st2 (base : Word) (s : MachineState) := readHalf (post base 68 b2.res s) 0
theorem block2 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 68) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 255#64) :
    Steps im s 17 20 (st2 base s) := by
  have ho : b2.res.obligs s := by
    simp only [Result.obligs,b2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]
    decide
  have hs := run2 code s hp ho
  refine hs.trans (half2 code _ (jump2 base s) ?_)
  change accessValid ((rv64_remu (s.getReg .x15) (s.getReg .x6) <<< (1 : Nat)) + 16768792#64 + 0) 2 = true
  rw [h6]
  exact validHalf _ 255#64 16768792#64 0 (by decide) (by decide) (by decide) (by decide)
def st3 (base : Word) (s : MachineState) := readHalf (post base 85 b3.res s) 0
theorem block3 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 85) (h5 : s.getReg .x5 = 4096#64) :
    Steps im s 39 63 (st3 base s) := by
  have ho : b3.res.obligs s := by
    simp only [Result.obligs,b3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]
    decide
  have hs := run3 code s hp ho
  refine hs.trans (half3 code _ (jump3 base s) ?_)
  exact validHalf _ 1445#64 16761852#64 0 (by decide) (by decide) (by decide) (by decide)
def st4 (base : Word) (s : MachineState) := readHalf (post base 124 b4.res s) 0
theorem block4 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 124) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    Steps im s 20 32 (st4 base s) := by
  have ho : b4.res.obligs s := by
    simp only [Result.obligs,b4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]
    decide
  have hs := run4 code s hp ho
  refine hs.trans (half4 code _ (jump4 base s) ?_)
  change accessValid ((rv64_remu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat))) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) + 0) 2 = true
  rw [h6,h17]
  exact validHalf _ 1445#64 16761852#64 0 (by decide) (by decide) (by decide) (by decide)
def st5 (base : Word) (s : MachineState) := readHalf (post base 144 b5.res s) 0
theorem block5 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 144) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    Steps im s 20 32 (st5 base s) := by
  have ho : b5.res.obligs s := by
    simp only [Result.obligs,b5.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]
    decide
  have hs := run5 code s hp ho
  refine hs.trans (half5 code _ (jump5 base s) ?_)
  change accessValid ((rv64_remu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat))) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) + 0) 2 = true
  rw [h6,h17]
  exact validHalf _ 1445#64 16761852#64 0 (by decide) (by decide) (by decide) (by decide)
def st6 (base : Word) (s : MachineState) := readHalf (post base 164 b6.res s) 0
theorem block6 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 164) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    Steps im s 20 32 (st6 base s) := by
  have ho : b6.res.obligs s := by
    simp only [Result.obligs,b6.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]
    decide
  have hs := run6 code s hp ho
  refine hs.trans (half6 code _ (jump6 base s) ?_)
  change accessValid ((rv64_remu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat))) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) + 0) 2 = true
  rw [h6,h17]
  exact validHalf _ 1445#64 16761852#64 0 (by decide) (by decide) (by decide) (by decide)
def st7 (base : Word) (s : MachineState) := readHalf (post base 184 b7.res s) 0
theorem block7 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 184) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    Steps im s 20 32 (st7 base s) := by
  have ho : b7.res.obligs s := by
    simp only [Result.obligs,b7.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]
    decide
  have hs := run7 code s hp ho
  refine hs.trans (half7 code _ (jump7 base s) ?_)
  change accessValid ((rv64_remu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat))) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) + 0) 2 = true
  rw [h6,h17]
  exact validHalf _ 1445#64 16761852#64 0 (by decide) (by decide) (by decide) (by decide)
def st8 (base : Word) (s : MachineState) := readHalf (post base 204 b8.res s) 0
theorem block8 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 204) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    Steps im s 16 22 (st8 base s) := by
  have ho : b8.res.obligs s := by
    simp only [Result.obligs,b8.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]
    decide
  have hs := run8 code s hp ho
  refine hs.trans (half8 code _ (jump8 base s) ?_)
  change accessValid ((rv64_remu (s.getReg .x14) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) + 0) 2 = true
  rw [h6,h17]
  exact validHalf _ 1445#64 16761852#64 0 (by decide) (by decide) (by decide) (by decide)
def st9 (base : Word) (s : MachineState) := readHalf (post base 220 b9.res s) 0
theorem block9 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 220) (h5 : s.getReg .x5 = 4096#64) :
    Steps im s 19 25 (st9 base s) := by
  have ho : b9.res.obligs s := by
    simp only [Result.obligs,b9.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]
    decide
  have hs := run9 code s hp ho
  refine hs.trans (half9 code _ (jump9 base s) ?_)
  exact validHalf _ 2025#64 16764742#64 0 (by decide) (by decide) (by decide) (by decide)
def st10 (base : Word) (s : MachineState) := readHalf (post base 239 b10.res s) 0
theorem block10 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 239) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 2025#64) (h17 : s.getReg .x17 = 16764742#64) :
    Steps im s 16 22 (st10 base s) := by
  have ho : b10.res.obligs s := by
    simp only [Result.obligs,b10.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]
    decide
  have hs := run10 code s hp ho
  refine hs.trans (half10 code _ (jump10 base s) ?_)
  change accessValid ((rv64_remu (s.getReg .x14) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) + 0) 2 = true
  rw [h6,h17]
  exact validHalf _ 2025#64 16764742#64 0 (by decide) (by decide) (by decide) (by decide)
def st11 (base : Word) (s : MachineState) := readHalf (post base 255 b11.res s) 0
theorem block11 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 255) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 2025#64) (h17 : s.getReg .x17 = 16764742#64) :
    Steps im s 16 22 (st11 base s) := by
  have ho : b11.res.obligs s := by
    simp only [Result.obligs,b11.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]
    decide
  have hs := run11 code s hp ho
  refine hs.trans (half11 code _ (jump11 base s) ?_)
  change accessValid ((rv64_remu (s.getReg .x14) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) + 0) 2 = true
  rw [h6,h17]
  exact validHalf _ 2025#64 16764742#64 0 (by decide) (by decide) (by decide) (by decide)
def st12 (base : Word) (s : MachineState) := (post base 271 b12.res s).setPC (s.getReg .x1 &&& ~~~1#64)
theorem block12 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 271) (h5 : s.getReg .x5 = 4096#64) :
    Steps im s 12 12 (st12 base s) := by
  have ho : b12.res.obligs s := by
    simp only [Result.obligs,b12.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]
    decide
  have hs := run12 code s hp ho
  exact hs.trans (ShrincsGolfCandidate.S2795.Machine.Base.Steps.of_ret code 282 (by decide +kernel) _ (jump12 base s))
#print axioms block3
end Alias29.Images.Fields
