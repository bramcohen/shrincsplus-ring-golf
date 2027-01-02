import VerifierPathBudget2752
import VerifierPathFoldLoop

/-! The repeating verifier path for any of the four layers. The first
parent is already in x21:x20. A successful path stops at PC 11696,
before the test for the last layer. -/
namespace Alias29.U2752.Verifier.PathFold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Wire (pathMod)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {k : Fin 4}
open PathBudget (start repeats AtReader)

def layer (h : Hash) (sig : Wire.Sig2752 k) (l : Fin 4)
    (kind tree dir height : Word) (x : BitVec 128) : Report :=
  eval h sig kind tree (repeats k l.succ) (start k l.succ) dir height x

/-- The output node and address registers, together with the frame
from tree entry. Complete also gives the path table and next cursor. -/
structure Done (z s t : MachineState) (sig : Wire.Sig2752 k) (l : Fin 4)
    (kind tree dir : Word) (y : BitVec 128) : Prop where
  complete : Parent.Complete s t sig (start k l.succ) (repeats k l.succ)
  pc : t.pc = 11696
  output : NodeAt t kind tree (dir >>> repeats k l.succ) (s.getReg .x25) y
  layer : (t.getReg .x23).toNat = l.val
  control : t.getReg .x4 = Order.row l.val
  mem : ∀ w : Word, w.toNat < 4096 ∨ 4192 ≤ w.toNat → t.getMem w = z.getMem w

variable {z s : MachineState} {kind tree dir height : Word} {x y : BitVec 128}
  {sig : Wire.Sig2752 k} {l : Fin 4}

/-- The machine uses the exact instruction, ordinary-cycle and HASH
counts from the report. Only the success case has a continuation. -/
theorem run (h : Hash) (r : AtReader z s sig l) (a : NodeAt s kind tree dir height x) :
    let out := layer h sig l kind tree dir height x
    (∀ y, out.node = some y →
      ∃ t, Done z s t sig l kind tree dir y ∧ Unary.Run h s t out.steps out.ordinary out.blocks) ∧
    (out.node = none → Halt h s out.steps out.ordinary out.blocks) := by
  have result := loop h r.pc a r.ready
  refine ⟨?_, result.fail⟩
  intro y ok
  obtain ⟨t, c, node, path⟩ := result.pass y ok
  refine ⟨t, ⟨c, ?_, ?_, ?_, (c.regs _ (by decide)).trans r.control,
    fun w hw => (c.mem w hw).trans (r.mem w hw)⟩, path⟩
  · rw [c.pc, r.pc]
    rfl
  · exact ⟨(c.regs _ (by decide)).trans a.kind, (c.regs _ (by decide)).trans a.tree,
      by rw [c.index, a.dir, repeats], c.height.trans (c.regs _ (by decide)), node⟩
  · rw [c.regs _ (by decide), r.layer]

/-- On success the earlier ordinary-cycle budget is exact, including
the extra instruction on each odd direction. -/
theorem success (h : Hash) (r : AtReader z s sig l) (a : NodeAt s kind tree dir height x)
    (ok : (layer h sig l kind tree dir height x).node = some y) :
    let i := start k l.succ
    let n := repeats k l.succ
    ∃ t, Done z s t sig l kind tree dir y ∧
      Unary.Run h s t (instructions k i dir n) (Parent.budget k i dir n) n := by
  obtain ⟨t, done, path⟩ := (run h r a).1 y ok
  have b := bound h sig kind tree (repeats k l.succ) (start k l.succ) dir height x
  obtain ⟨steps, cost, calls⟩ := b.pass (ok ▸ Option.some_ne_none y)
  unfold layer at path
  rw [steps, cost, calls] at path
  exact ⟨t, done, path⟩

/-- A bad record spends no HASH on its rejecting iteration. Halt.execute
identifies the failure state and charges for every trailing fuel value. -/
theorem failure (h : Hash) (r : AtReader z s sig l) (a : NodeAt s kind tree dir height x)
    (bad : (layer h sig l kind tree dir height x).node = none) :
    let out := layer h sig l kind tree dir height x
    Halt h s out.steps out.ordinary out.blocks ∧ out.blocks < repeats k l.succ :=
  ⟨(run h r a).2 bad,
    (bound h sig kind tree (repeats k l.succ) (start k l.succ) dir height x).fail bad⟩

/-- Both outcomes fit the profile-specific path allowance and the
uniform bounds of 93 instructions and 140 ordinary cycles per record. -/
theorem limits (h : Hash) (sig : Wire.Sig2752 k) (l : Fin 4)
    (kind tree dir height : Word) (x : BitVec 128) :
    let out := layer h sig l kind tree dir height x
    let n := repeats k l.succ
    out.steps ≤ 93*n ∧ out.ordinary ≤ 140*n ∧ out.blocks ≤ n ∧
    out.ordinary ≤ PathBudget.bound k (start k l.succ) n := by
  have b := bound h sig kind tree (repeats k l.succ) (start k l.succ) dir height x
  exact ⟨b.steps.trans (instructions_le _ _ _ _), b.ordinary.trans (Parent.budget_le _ _ _ _),
    b.blocks, b.ordinary.trans (PathBudget.budget_le _ _ _ _)⟩

end Alias29.U2752.Verifier.PathFold
