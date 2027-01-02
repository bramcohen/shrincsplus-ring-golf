import VerifierParentReduce

/-! Store the reduced parent as the current node and test the updated
height. Both paths use the same backward branch displacement. -/
namespace Alias29.U2752.Verifier.Parent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def finish := climb.drop 104

theorem Site.finishAt {pc : Word} (h : Site pc) : CodeAt image (pc + 416) finish := by
  rcases h with rfl | rfl
  all_goals exact CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

abbrev update.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x28) (.c 1#64))
  ⟨⟨{ RegFile.init with r20 := (.reg .x10), r21 := (.reg .x11), r28 := e0 }, [], []⟩, (.ite .ltu e0 (.reg .x25) (.c 0xe60#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem update : (symRun {} finish 4096 4) = some update.res := by rfl

def changed : List Reg := [.x20,.x21,.x28] ++ scratch

def nextPC (s : MachineState) : Word :=
  if (s.getReg .x28 + 1).toNat < (s.getReg .x25).toNat then s.pc else s.pc + 432

structure Frame (s v : MachineState) : Prop where
  regs : RegsPreserved changed s v
  mem : ∀ w : Word, w.toNat < 4096 ∨ 4192 ≤ w.toNat → v.getMem w = s.getMem w

structure Done (s v : MachineState) (a : BitVec 256) : Prop extends Frame s v where
  pc : v.pc = nextPC s
  node : v.getReg .x21 ++ v.getReg .x20 = PathMerge.parent a
  height : v.getReg .x28 = s.getReg .x28 + 1
  index : v.getReg .x22 = s.getReg .x22 >>> 1
  next : v.getReg .x24 = s.getReg .x24 + 32

variable {s t u v : MachineState} {p : Pair} {a : BitVec 256}

private theorem save (site : Site s.pc) (r : Reduced s u a) :
    ∃ v, Steps image u 4 4 v ∧ Done s v a := by
  have run := symRun_reloc update rfl site.finishAt u r.pc trivial
  have pc : update.res.pc.eval u + (s.pc + 416 - 4096#64) = nextPC s := by
    change (if (u.getReg .x28 + 1).ult (u.getReg .x25) then (3680 : Word) else 4112)
        + (s.pc + 416 - 4096#64) = _
    simp only [r.regs .x28 (by decide), r.regs .x25 (by decide), BitVec.ult, decide_eq_true_eq, nextPC]
    split
    · rw [bv_reloc_off s.pc 416 3680 0#64 rfl, BitVec.add_zero]
    · exact bv_reloc_off _ _ _ _ rfl
  rw [pc] at run
  refine ⟨_, run, ⟨?_, r.mem⟩, rfl, r.node, ?_, r.index, r.next⟩
  · exact r.regs.trans (SymState.regsPreserved (st := update.res.st)
      (clob := [.x20,.x21,.x28]) (by decide) u _) (fun _ h => List.mem_append_right _ h)
      (fun _ h => List.mem_append_left _ h)
  · exact congrArg (· + 1) (r.regs .x28 (by decide))

/-- Every possible reply reaches either the same reader or the
fall-through PC, according to the unsigned comparison. -/
theorem resume (site : Site s.pc) (call : Order.AtParent s t p) (a : BitVec 256) :
    ∃ v, Steps image (writeHash t a) 14 17 v ∧ Done s v a := by
  obtain ⟨u, first, reduced⟩ := reduce site call a
  obtain ⟨v, last, out⟩ := save site reduced
  exact ⟨v, first.trans last, out⟩

theorem Done.current (d : Done s v a) : Sibling.current v = (PathMerge.parent a).toNat := by
  rw [← d.node, BitVec.toNat_append, Nat.or_comm, nat_lor_eq_add_of_shift (v.getReg .x20).isLt,
    Nat.mul_comm]
  rfl

theorem Done.bound (d : Done s v a) : Sibling.current v < 131 * 2^120 := by
  rw [d.current, PathMerge.parent_value]
  have := (a.extractLsb' 0 120).isLt
  omega

#print axioms Site.finishAt
#print axioms resume
#print axioms Done.current
#print axioms Done.bound
end Alias29.U2752.Verifier.Parent
