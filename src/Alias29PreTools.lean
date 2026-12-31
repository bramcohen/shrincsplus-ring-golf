import Alias29PreBlocks
import Alias29TreeKeyLeaf
/- Adapted from 2756 Match/Machine/SignPre0. -/
namespace Alias29.Images.FieldTree.Pre
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Dp (Ret MemEqOutside)
open Startup (callerClob rv64_divu_ofNat)
open Alias29.Images.Tree (htN htHeight)
open Sr (mTop SKIP_K)
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
theorem srun {image : Image} {s t : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {Q : MachineState → α → ExecCost → Prop} (hs : Steps image s k cyc t)
    (hr : SimRun image t ideal m (fun u a c => Q u a ((ExecCost.mk k cyc 0 0).add c))) (hm : k + m ≤ m') : SimRun image s ideal m' Q :=
  (SimRun.steps_then hs hr).conseq hm (by rintro _ _ _ ⟨_, h, _, rfl⟩ _; exact h)

/-- Straight-line steps that end the computation. -/
theorem sdone {image : Image} {s t : MachineState} {k cyc m : Nat} {α : Type} {v : α}
    {Q : MachineState → α → ExecCost → Prop} (hs : Steps image s k cyc t) (hq : Q t v ⟨k, cyc, 0, 0⟩) (hm : k ≤ m) : SimRun image s (pure v) m Q :=
  (SimRun.of_steps_val v hs).conseq hm (by rintro _ _ _ ⟨rfl, rfl, rfl⟩ _; exact hq)
theorem ofN {a k : Nat} (h : a + k < 2 ^ 64) : (BitVec.ofNat 64 a + BitVec.ofNat 64 k).toNat = a + k := by
  rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt h]
theorem node_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {nd : Node} (hm : MemEqOutside rs s t) (h : NodeAt s (BitVec.ofNat 64 a) nd)
    (ha : a + 24 < 2 ^ 64) (hr : ∀ rng ∈ rs, rng.2 ≤ a ∨ a + 24 ≤ rng.1) : NodeAt t (BitVec.ofNat 64 a) nd := by
  refine NodeAt.of_memEqOutside hm h (fun r h => ?_) (fun r h => ?_) (fun r h => ?_) <;> have := hr r h
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofN (by omega)]; omega
  · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ofN (by omega)]; omega
theorem coef_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s (BitVec.ofNat 64 a) cs) (ha : a < 2 ^ 32)
    (hr : ∀ rng ∈ rs, rng.2 ≤ a ∨ a + 808 ≤ rng.1) : CoefAt t (BitVec.ofNat 64 a) cs := by
  have := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun r hrm => ?_).trans h.last⟩
  · rw [← BitVec.ofNat_add]; exact node_frame hm (by rw [BitVec.ofNat_add]; exact h.mem i hi) (by omega) fun r hrm => by have := hr r hrm; omega
  · have := hr r hrm
    rw [show (800#64 : Word) = BitVec.ofNat 64 800 from rfl, ofN (by omega)]; omega

macro "rng" : tactic => `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true])
theorem fr {rs : List (Nat × Nat)} {s t : MachineState} (hm : MemEqOutside rs s t) {a : Nat} (ha : a < 2 ^ 64) (hr : ∀ rng ∈ rs, a < rng.1 ∨ rng.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := hm _ fun r h => by rw [bv_ofNat_toNat_of_lt ha]; exact hr r h
/-- The metadata row stays where nothing is written. -/
theorem mv_keep {rs : List (Nat × Nat)} {s t : MachineState} (h : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, r.2 ≤ RODATA_LO) : MetaV t (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0 := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have k : ∀ n, n < 128 → t.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * 0) + BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * 0) + BitVec.ofNat 64 n) :=
    fun n hn => by rw [bv_ofNat_add]; exact fr hm (by omega) fun r hrm => by have := hr r hrm; omega
  have k0 := k 0 (by decide)
  rw [BitVec.add_zero] at k0
  exact ⟨k0.trans h.h, (k 8 (by decide)).trans h.n, (k 24 (by decide)).trans h.L, (k 32 (by decide)).trans h.w, (k 48 (by decide)).trans h.T, (k 56 (by decide)).trans h.cap⟩
theorem sbind {image : Image} {s : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {m₁ m₂ m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop} (h : SimRun image s p m₁ P)
    (hf : ∀ t a c, P t a c → SimRun image t (f a) m₂ (fun u b c' => Q u b (c.add c'))) (hm : m₁ + m₂ ≤ m) : SimRun image s (p >>= f) m Q :=
  (h.bind fun t a c hp _ => hf t a c hp).conseq hm (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

/-- Registers that the routine changes before `bgs_sign`, with those that it restores. -/
def Lc : List Reg := callerClob ++ [.x2, .x20, .x21, .x22, .x27]
structure UBFAt (s : MachineState) (tr lf cr : Nat) (m : Word) : Prop where
  hdr : s.getMem (ubA 0) = BitVec.ofNat 64 (4 + lf * 2 ^ 12)
  tree : s.getMem (ubA 8) = BitVec.ofNat 64 tr
  z0 : s.getMem (ubA 48) = 0#64
  z1 : s.getMem (ubA 56) = 0#64
  carry : s.getMem (ubA 96) = BitVec.ofNat 64 cr
  row : s.getMem (ubA 104) = m
  offers : s.getMem (ubA 112) = BitVec.ofNat 64 (mTop 4)
  refused : s.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K
  state : s.getMem (ubA 144) = 0#64
def CODE_open_pad := unpack 32 36 Sections.CODE_open_pad
abbrev lowCheck.res : Result := eval% ((symRun {} (CODE_open_pad.take 2) Sign.PC_CODE_open_pad 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem lowCheck : (symRun {} (CODE_open_pad.take 2) Sign.PC_CODE_open_pad 60) = some lowCheck.res := Eq.refl (some lowCheck.res)
#print axioms lowCheck
abbrev lowJump.res : Result := eval% ((symRun {} ((CODE_open_pad.drop 2).take 1) (Sign.PC_CODE_open_pad + 8#64) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem lowJump : (symRun {} ((CODE_open_pad.drop 2).take 1) (Sign.PC_CODE_open_pad + 8#64) 60) = some lowJump.res := Eq.refl (some lowJump.res)
#print axioms lowJump

theorem lowRoute {l : Nat} (hl : l < 3) : FullRoute Sign.image entSG l := by
  intro s hp h8
  obtain ⟨t, st, pt, rt, r, m⟩ := call_step tree_entSG.ht_leaf_c3 s hp
  have t8 := (r .x8 (by decide)).trans h8
  have a : Steps Sign.image t 2 2 (lowCheck.res.toState t) :=
    symRun_sound lowCheck (CodeAt.sub Sections.sign_CODE_open_pad_at 0 2 (by decide)) t pt trivial
  have p : (lowCheck.res.toState t).pc = Sign.PC_CODE_open_pad + 8#64 := by
    interval_cases l <;> simp only [Result.toState_pc, lowCheck.res, E.eval, CmpOp.eval, t8] <;> decide
  have b : Steps Sign.image (lowCheck.res.toState t) 1 1 (lowJump.res.toState (lowCheck.res.toState t)) :=
    symRun_sound lowJump (CodeAt.sub Sections.sign_CODE_open_pad_at 2 1 (by decide)) _ p trivial
  have r1 : RegsPreserved [.x5] t (lowCheck.res.toState t) := SymState.regsPreserved rfl t _
  have r2 : RegsPreserved [] (lowCheck.res.toState t) (lowJump.res.toState (lowCheck.res.toState t)) := SymState.regsPreserved rfl _ _
  refine ⟨_, 4, le_rfl, (st.trans a).trans b, rfl, ?_, (r.trans r1 (c := [.x1,.x5]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide), m⟩
  rw [r2 .x1 (by decide), r1 .x1 (by decide), rt]

end Alias29.Images.FieldTree.Pre
