import VerifierPathRows

/-! The verifier's tree prefix restores the cursor saved by draw,
then takes the deep or shallow path to the first parent. -/
namespace Alias29.U2752.Verifier.PathBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

def part (i n : ℕ) := (tree.drop i).take n
abbrev pick.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x4) (.c 64#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r5 := (.c 0x1000#64), r6 := (.ld (.c 0x1140#64)), r7 := (.ld (.c 0x1148#64)), r8 := e1, r22 := (.reg .x26), r24 := (.ld (.c 0x1130#64)), r28 := (.c 0#64) }, [], [.valid ⟨(some (.reg .x4)), 64#64⟩ 8]⟩, (.ite .ltu (.reg .x26) e1 (.c 0x2b2c#64) (.c 0x2b20#64)), .branch, 8, 8⟩
theorem pick : (symRun {} (part 0 8) 11008 8) = some pick.res := by rfl
abbrev adjust.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x8) (.c 1#64))
  ⟨⟨{ RegFile.init with r8 := e0, r22 := (.bin .sub (.reg .x26) e0), r28 := (.c 1#64) }, [], []⟩, (.c 0x2b2c#64), .fuel, 3, 3⟩
theorem adjust : (symRun {} (part 8 3) 11040 3) = some adjust.res := by rfl
abbrev load.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r25 := (.ld (.bin .add (.reg .x4) (.c 88#64))), r26 := (.bin .add (.bin .sll (.reg .x23) (.c 12#64)) (.c 0x200#64)) }, [], [.valid ⟨(some (.reg .x4)), 88#64⟩ 8]⟩, (.c 0x2b38#64), .fuel, 3, 3⟩
theorem load : (symRun {} (part 11 3) 11052 3) = some load.res := by rfl

private theorem pickAt : CodeAt image 11008 (part 0 8) :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

private theorem adjustAt : CodeAt image 11040 (part 8 3) :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

private theorem loadAt : CodeAt image 11052 (part 11 3) :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

def setupCost (k l : Fin 4) := 11 + 3 * shallow k l

structure Tree {k : Fin 4} (s : MachineState) (sig : Wire.Sig2752 k) (l : Fin 4) : Prop where
  pc : s.pc = 11008
  tab : Parent.Loaded s sig
  saved : s.getMem 4400 = cursor k l.succ
  control : s.getReg .x4 = Order.row l.val
  layer : (s.getReg .x23).toNat = l.val
  constants : Row s l
  flag : (if (s.getReg .x26).toNat < cutoff l then 0 else 1) = shallow k l

/-- A shallow leaf starts one level higher and skips half the
deep positions. The first parent uses kind 2 of the current layer. -/
def leafIndex (l : Fin 4) (lf : Word) :=
  if lf.toNat < cutoff l then lf else lf - (BitVec.ofNat 64 (cutoff l) >>> (1 : Nat))

def treeKind (l : Fin 4) := (BitVec.ofNat 64 l.val <<< (12 : Nat)) + 512#64

structure Prepared (s v : MachineState) (k l : Fin 4) : Prop where
  pc : v.pc = 11064
  ptr : v.getReg .x24 = cursor k l.succ
  control : v.getReg .x4 = Order.row l.val
  layer : (v.getReg .x23).toNat = l.val
  depth : (v.getReg .x28).toNat = shallow k l
  bound : (v.getReg .x25).toNat = limit l
  mem : ∀ w, v.getMem w = s.getMem w
  index : v.getReg .x22 = leafIndex l (s.getReg .x26)
  node : Sibling.current v = Sibling.current s
  sibling : Sibling.value v = Last.wide (s.getMem 4416) (s.getMem 4424)
  kind : v.getReg .x26 = treeKind l
  position : v.getReg .x27 = s.getReg .x27

variable {s : MachineState} {k l : Fin 4} {sig : Wire.Sig2752 k}

private theorem Tree.pick_steps (h : Tree s sig l) :
    ∃ u, Steps image s (8 + 3 * shallow k l) (8 + 3 * shallow k l) u ∧
      u.pc = 11052 ∧ u.getReg .x24 = cursor k l.succ ∧
      u.getReg .x4 = Order.row l.val ∧ (u.getReg .x23).toNat = l.val ∧
      (u.getReg .x28).toNat = shallow k l ∧ (∀ w, u.getMem w = s.getMem w) ∧
      u.getReg .x22 = leafIndex l (s.getReg .x26) ∧ Sibling.current u = Sibling.current s ∧
      Sibling.value u = Last.wide (s.getMem 4416) (s.getMem 4424) ∧
      u.getReg .x27 = s.getReg .x27 := by
  have valid : pick.res.obligs s := by
    simp only [Result.obligs, pick.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.control]
    exact (row_addresses l).2.2.1
  have run := symRun_sound pick pickAt s h.pc valid
  let t := pick.res.toState s
  have next : t.pc = if (s.getReg .x26).toNat < cutoff l then 11052 else 11040 := by
    change (if (s.getReg .x26).ult (s.getMem (s.getReg .x4 + 64)) then (11052 : Word)
      else 11040) = _
    have small := (parameters l).2.2.1
    simp only [h.control, h.constants.cut, BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cutoff l < 2^64), decide_eq_true_eq]
  rw [← h.flag]
  split
  · rename_i deep
    rw [if_pos deep] at next
    exact ⟨t, run, next, h.saved, h.control, h.layer, rfl, fun _ => rfl,
      (if_pos deep).symm, rfl, rfl, rfl⟩
  · rename_i short
    rw [if_neg short] at next
    have tail := symRun_sound adjust adjustAt t next trivial
    refine ⟨_, run.trans tail, rfl, h.saved, h.control, h.layer, rfl, fun _ => rfl,
      ?_, rfl, rfl, rfl⟩
    change s.getReg .x26 - (s.getMem (s.getReg .x4 + 64) >>> (1 : Nat)) = _
    rw [leafIndex, if_neg short, h.control, h.constants.cut]

theorem Tree.setup (h : Tree s sig l) :
    ∃ v, Steps image s (setupCost k l) (setupCost k l) v ∧ Prepared s v k l := by
  obtain ⟨u, run, pc, ptr, ctrl, layer, depth, mem, idx, x, y, pos⟩ := h.pick_steps
  have valid : load.res.obligs u := by
    simp only [Result.obligs, load.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ctrl]
    exact (row_addresses l).2.2.2
  have tail : Steps image u 3 3 _ := symRun_sound load loadAt u pc valid
  have num : 8 + 3 * shallow k l + 3 = setupCost k l := by unfold setupCost; omega
  have full := run.trans tail
  rw [num] at full
  have tag : (u.getReg .x23 <<< (12 : Nat)) + 512#64 = treeKind l := by
    rw [treeKind, ← layer, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨_, full, rfl, ptr, ctrl, layer, depth, ?_, mem, idx, x, y, tag, pos⟩
  change (u.getMem (u.getReg .x4 + 88)).toNat = _
  have small := (parameters l).2.2.2
  rw [ctrl, mem, h.constants.bound, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

#print axioms Tree.setup
end Alias29.U2752.Verifier.PathBudget
