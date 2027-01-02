import VerifierPositionCode
import VerifierPositionWords

/-! Coordinates and profile storage on the four paths through `position`. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 450000

private theorem coords (z : Word) (off mass width dx dy : ℕ)
    (lo : off ≤ z.toNat) (hi : z.toNat < 312698880)
    (small : 0 < mass ∧ mass < 1024 ∧ 0 < width ∧ width < 1024 ∧ dx < 1024 ∧ dy < 1024) :
    let w := BitVec.ofNat 64 width
    let q := rv64_divu (z + -BitVec.ofNat 64 off) (BitVec.ofNat 64 mass)
    (rv64_remu q w + BitVec.ofNat 64 dx).toNat = dx + (z.toNat-off)/mass%width ∧
    (rv64_divu q w + BitVec.ofNat 64 dy).toNat = dy + (z.toNat-off)/mass/width := by
  obtain ⟨hm, hm', hw, hw', hx, hy⟩ := small
  have size (k : ℕ) (hk : k < 312698880) : (BitVec.ofNat 64 k).toNat = k :=
    bv_ofNat_toNat_of_lt (by omega)
  have nz (k : ℕ) (h : 0 < k) (hk : k < 1024) : BitVec.ofNat 64 k ≠ 0#64 := by
    rw [Ne, ← BitVec.toNat_inj, size _ (by omega)]
    exact Nat.ne_of_gt h
  have safe : BitVec.ofNat 64 off ≤ z := by
    rw [BitVec.le_def, size _ (by omega)]
    exact lo
  dsimp only
  rw [← BitVec.sub_eq_add_neg, BitVec.toNat_add, BitVec.toNat_add,
    rv64_remu_toNat _ _ (nz _ hw hw'), rv64_divu_toNat _ _ (nz _ hw hw'),
    rv64_divu_toNat _ _ (nz _ hm hm'), BitVec.toNat_sub_of_le safe,
    size off (by omega), size mass (by omega), size width (by omega),
    size dx (by omega), size dy (by omega)]
  have c := Nat.mod_lt ((z.toNat-off)/mass) hw
  have r : (z.toNat-off)/mass/width ≤ z.toNat :=
    (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  rw [Nat.mod_eq_of_lt (by omega : (z.toNat-off)/mass%width + dx < 2^64),
    Nat.mod_eq_of_lt (by omega : (z.toNat-off)/mass/width + dy < 2^64)]
  exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩

def scratch : List Reg := [.x8,.x9,.x12,.x16]

structure Box (s t : MachineState) (x y k : ℕ) : Prop where
  pc : t.pc = 4728
  col : (t.getReg .x16).toNat = x
  row : (t.getReg .x12).toNat = y
  regs : RegsPreserved scratch s t
  mem : ∀ p, t.getMem p = if p = 4392 then BitVec.ofNat 64 k else s.getMem p

variable {s : MachineState} {n : ℕ}

theorem first (pc : s.pc = 4684) (base : s.getReg .x5 = 4096)
    (idx : (s.getReg .x9).toNat = n) (hi : n < 312698880) :
    ∃ t, Steps image s 11 20 t ∧ Box s t (n/745%960) (n/745/960) 0 := by
  have ok : box0.res.obligs s := by
    simp only [Result.obligs, box0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  have xy := coords (s.getReg .x9) 0 745 960 0 0 (by omega) (by omega) (by decide)
  simp only [idx,
    BitVec.neg_zero, BitVec.add_zero, Nat.zero_add, Nat.sub_zero] at xy
  refine ⟨_, path box0 pc ok, rfl, ?_, ?_,
    SymState.regsPreserved (st := box0.res.st) (by decide) s _, ?_⟩
  · simp only [Result.toState_getReg, box0.res, RegFile.get, E.eval, BinOp.eval]
    exact xy.1
  · simp only [Result.toState_getReg, box0.res, RegFile.get, E.eval, BinOp.eval]
    exact xy.2
  intro p
  simp only [Result.toState_getMem, box0.res, memEval, Addr.eval, E.eval, base]
  rfl

theorem right (pc : s.pc = 4632) (base : s.getReg .x5 = 4096)
    (idx : (s.getReg .x9).toNat = n) (lo : 223142400 ≤ n) (hi : n < 312698880) :
    let d := n - 223142400
    ∃ t, Steps image s 13 22 t ∧ Box s t (960+d/820%32) (d/820/32) 1 := by
  have ok : box1.res.obligs s := by
    simp only [Result.obligs, box1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  have xy := coords (s.getReg .x9) 223142400 820 32 960 0 (by omega) (by omega) (by decide)
  simp only [idx, BitVec.add_zero, Nat.zero_add] at xy
  have neg : -BitVec.ofNat 64 223142400 = 18446744073486409216#64 := by decide
  rw [neg] at xy
  refine ⟨_, path box1 pc ok, rfl, ?_, ?_,
    SymState.regsPreserved (st := box1.res.st) (by decide) s _, ?_⟩
  · simp only [Result.toState_getReg, box1.res, RegFile.get, E.eval, BinOp.eval]
    exact xy.1
  · simp only [Result.toState_getReg, box1.res, RegFile.get, E.eval, BinOp.eval]
    exact xy.2
  intro p
  simp only [Result.toState_getMem, box1.res, memEval, Addr.eval, E.eval, base]
  rfl

theorem below (pc : s.pc = 4580) (base : s.getReg .x5 = 4096)
    (idx : (s.getReg .x9).toNat = n) (lo : 231329280 ≤ n) (hi : n < 312698880) :
    let d := n - 231329280
    ∃ t, Steps image s 14 23 t ∧ Box s t (d/820%960) (312+d/820/960) 2 := by
  have ok : box2.res.obligs s := by
    simp only [Result.obligs, box2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  have xy := coords (s.getReg .x9) 231329280 820 960 0 312 (by omega) (by omega) (by decide)
  simp only [idx, BitVec.add_zero, Nat.zero_add] at xy
  have neg : -BitVec.ofNat 64 231329280 = 18446744073478222336#64 := by decide
  rw [neg] at xy
  refine ⟨_, path box2 pc ok, rfl, ?_, ?_,
    SymState.regsPreserved (st := box2.res.st) (by decide) s _, ?_⟩
  · simp only [Result.toState_getReg, box2.res, RegFile.get, E.eval, BinOp.eval]
    exact xy.1
  · simp only [Result.toState_getReg, box2.res, RegFile.get, E.eval, BinOp.eval]
    exact xy.2
  intro p
  simp only [Result.toState_getMem, box2.res, memEval, Addr.eval, E.eval, base]
  rfl

theorem last (pc : s.pc = 4528) (base : s.getReg .x5 = 4096)
    (idx : (s.getReg .x9).toNat = n) (lo : 310049280 ≤ n) (hi : n < 312698880) :
    let d := n - 310049280
    ∃ t, Steps image s 15 24 t ∧ Box s t (960+d/828%32) (312+d/828/32) 3 := by
  have ok : box3.res.obligs s := by
    simp only [Result.obligs, box3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  have xy := coords (s.getReg .x9) 310049280 828 32 960 312 (by omega) (by omega) (by decide)
  rw [idx] at xy
  have neg : -BitVec.ofNat 64 310049280 = 18446744073399502336#64 := by decide
  rw [neg] at xy
  refine ⟨_, path box3 pc ok, rfl, ?_, ?_,
    SymState.regsPreserved (st := box3.res.st) (by decide) s _, ?_⟩
  · simp only [Result.toState_getReg, box3.res, RegFile.get, E.eval, BinOp.eval]
    exact xy.1
  · simp only [Result.toState_getReg, box3.res, RegFile.get, E.eval, BinOp.eval]
    exact xy.2
  intro p
  simp only [Result.toState_getMem, box3.res, memEval, Addr.eval, E.eval, base]
  rfl

end Alias29.U2752.Verifier.Locate
