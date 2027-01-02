import Alias29PkQueries
import Alias29StartDiv
import Alias29StartBlocks
/- Adapted from Match/Machine/SignTopStrip and SignTopInit, plus S2795/Machine/VfCommonHelpers. -/
namespace Alias29.Images.Startup
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
def callerClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

theorem rv64_divu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  have hne : BitVec.ofNat 64 b ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt hb] at this; simp at this; omega
  apply BitVec.eq_of_toNat_eq
  rw [rv64_divu_toNat _ _ hne, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb,
    bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]


def HMSG_T : Nat := 108098
def PK_R : Nat := 5
abbrev PC_SG_strip := 17356#64
def CODE_SG_strip := window Hot.packed 3315 7
theorem codeAt_SG_strip : CodeAt Sign.image PC_SG_strip CODE_SG_strip :=
  codeWindow Sign.image PC_SG_strip Hot.packed 3322 3315 7
    (by simp only [Sign.image, Sign.code, Hot.packed]) rfl (by decide) (by decide)
/-- A node without its 19 low bits, in two registers. -/
theorem shr19 {nd : Node} : nodeLo0 nd >>> 19 ||| nodeLo1 nd <<< 45 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19) ∧
    nodeLo1 nd >>> 19 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19 / 2 ^ 64) := by
  have h := nd.isLt
  have e0 : (nodeLo0 nd).toNat = nd.toNat % 2 ^ 64 := by simp [nodeLo0, BitVec.extractLsb'_toNat]
  have e1 : (nodeLo1 nd).toNat = nd.toNat / 2 ^ 64 := by
    simp only [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, e0, e1, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      show nd.toNat / 2 ^ 64 * 2 ^ 45 % 2 ^ 64 = 2 ^ 45 * (nd.toNat / 2 ^ 64 % 2 ^ 19) by omega, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  · rw [BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega

abbrev stripIn.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x43dc#64), r5 := (.c 5#64), r12 := (.bin .mul (.reg .x12) (.c 5#64)), r17 := (.reg .x1) }, [], []⟩, (.c 0x2644#64), .jump, 4, 7⟩
theorem stripIn : (symRun {} ((CODE_SG_strip.drop 0).take 4) (PC_SG_strip + BitVec.ofNat 64 (4*0)) 60) = some stripIn.res := by rfl
abbrev stripOut.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 5#64), r12 := (.bin .divu (.reg .x12) (.c 5#64)) }, [], []⟩, (.bin .and (.reg .x17) (.c 0xfffffffffffffffe#64)), .jump, 3, 6⟩
theorem stripOut : (symRun {} ((CODE_SG_strip.drop 4).take 3) (PC_SG_strip + BitVec.ofNat 64 (4*4)) 60) = some stripOut.res := by rfl

/-- The wrapper keeps the caller's return address in x17 across divmod. -/
theorem strip_run (s : MachineState) (hp : s.pc = PC_SG_strip) {x : Nat} (hx : x < 2 ^ 128)
    (h0 : s.getReg .x10 = BitVec.ofNat 64 x) (h1 : s.getReg .x11 = BitVec.ofNat 64 (x / 2 ^ 64))
    (h2 : s.getReg .x12 = BitVec.ofNat 64 HMSG_T) :
    ∃ t k cyc, k ≤ 655 ∧ cyc ≤ 667 ∧ Steps Sign.image s k cyc t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (x / PK_R / HMSG_T) ∧
      t.getReg .x11 = BitVec.ofNat 64 (x / PK_R / HMSG_T / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (x / PK_R % HMSG_T) ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a : Steps Sign.image s 4 7 (stripIn.res.toState s) :=
    symRun_sound stripIn (CodeAt.sub codeAt_SG_strip 0 4 (by decide)) s hp trivial
  have r : RegsPreserved callerClob s (stripIn.res.toState s) := SymState.regsPreserved rfl _ _
  have ra : (stripIn.res.toState s).getReg .x17 = s.getReg .x1 := by
    simp only [Result.toState_getReg,stripIn.res,RegFile.get,E.eval]
  have d : (stripIn.res.toState s).getReg .x12 = BitVec.ofNat 64 (5 * HMSG_T) := by
    simp only [Result.toState_getReg,stripIn.res,RegFile.get,E.eval,BinOp.eval,h2]; decide
  obtain ⟨t,k,cy,hk,hc,b,p,q0,q1,q2,g,m⟩ :=
    divmod128_64_spec Sections.sign_CODE_divmod_128_64_at (stripIn.res.toState s)
      rfl _ _ (5 * HMSG_T) (by decide) (by decide) h0 h1 d
  rw [show (BitVec.ofNat 64 x).toNat + (BitVec.ofNat 64 (x / 2 ^ 64)).toNat * 2 ^ 64 = x by
    simp only [BitVec.toNat_ofNat]; omega] at q0 q1 q2
  have p' : t.pc = PC_SG_strip + BitVec.ofNat 64 (4*4) := p.trans (by change 17372#64 &&& ~~~1#64 = _; decide)
  have c : Steps Sign.image t 3 6 (stripOut.res.toState t) :=
    symRun_sound stripOut (CodeAt.sub codeAt_SG_strip 4 3 (by decide)) t p' trivial
  have f : RegsPreserved [.x5,.x12] t (stripOut.res.toState t) := SymState.regsPreserved rfl _ _
  have u : x / (5 * HMSG_T) = x / PK_R / HMSG_T := (Nat.div_div_eq_div_mul ..).symm
  have v : x % (5 * HMSG_T) / 5 = x / PK_R % HMSG_T := by unfold HMSG_T PK_R; omega
  rw [u] at q0 q1
  refine ⟨_,_,_,?_,?_,(a.trans b).trans c,?_,(f _ (by decide)).trans (q0.trans (BitVec.eq_of_toNat_eq (by simp))),
    (f _ (by decide)).trans q1,?_,(r.trans g (fun _ h => h) (by decide)).trans f (fun _ h => h) (by decide),m⟩
  · omega
  · omega
  · have eq := (g .x17 (by decide)).trans ra
    simp only [Result.toState_pc,stripOut.res,E.eval,BinOp.eval,eq]; rfl
  · rw [← v]
    simp only [Result.toState_getReg,stripOut.res,RegFile.get,E.eval,BinOp.eval,q2]
    exact rv64_divu_ofNat _ 5 (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by decide) (by decide)

#print axioms strip_run
end Alias29.Images.Startup
