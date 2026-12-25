import Uniform2752RingField2754
import Alias29SignExec
import Alias29StartSalt
import Alias29StartDispatch

/-! Statement and proofs; built by the lead before landing.

The guard `P2754 seed` (Uniform2752RingConditions2754) at the entry of an attempt: `KeepsGuard seed Startup.done` proved, and the `guard` field of `Links` (Alias29SignExec 27, 36).

* `done_sp`: `(done t a).getReg .x2 = t.getReg .x2` (`done s a := st70 (writeHash (st49 s) a)`, Alias29StartSalt 28; the two blocks do not write `x2`).
* `keepsGuard_done`: **`KeepsGuard seed Startup.done`**: `dp` by `dp.keep` with `Startup.outside` (Alias29StartSalt 33: every word below `4096` or from `4192` is unchanged, so the table range
  `[65536, 262144)` and the seed words `0x10`, `0x18` are), the stack facts and the two `sp` bounds by `done_sp`.
* `guard_2754`: the `guard` field of `Links` for `P v a := P2754 seed`, from `P2754_of_loaded` and `keepsGuard_done`, with `SignEntry seed (st10 u)` as the one named hypothesis `entry`.
* `entry_2754`: `entry` from the facts at the start state `s` and the top-tree exit: `SignEntry seed s` and `TopExit` (below).

**What `Pass` and `top` give toward `SignEntry` at `st10 u`.** `Pass s u x y` (Alias29StartAfter 47) has `keepMem : keep s u` (the words below `80`, `[65536, 262144)`, `[393216, 423680)` and
from `16736248` are those of `s`), `top : pairAt u x y` and `nonzero`; `branch u` (Alias29StartEntry 51) gives `(st10 u).mem = u.mem` and the same `x2`. So the **seed words** `0x10` and `0x18`
at `st10 u` are those of `s` (both below `80`); this module uses that. The top-tree run's postcondition (`Links.tree`) carries `u.pc = 4136`, the budget and `Pass`/`top`, and `top` is an abstract
predicate (`ctx` in Alias29TreeCommon 57, whose `Outcome` adds only `keep s u`): **no register fact**. So `StackMS` and the `sp` bounds at `st10 u` do not follow from `Pass` and `top`; they need
`u.x2 = s.x2` and `pc = 4136`, stated as the named Prop `TopExit`, and the stack facts of `Pre.Inputs` and the bounds at the start state `s`, the Prop `SignEntry seed s`. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FieldTree

theorem done_sp (t : MachineState) (a : BitVec 256) : (Startup.done t a).getReg .x2 = t.getReg .x2 := by
  first
  | rfl
  | (simp only [Startup.done, Startup.st70, Startup.st49, Result.toState_getReg]; rfl)

/-- **The guard survives the hash response `done`.** -/
theorem keepsGuard_done (seed : BitVec 128) : KeepsGuard seed Startup.done := by
  intro t a hu
  obtain ⟨hd, hi, up, lo⟩ := hu
  obtain ⟨sd, st, sr⟩ := inputs_parts hi
  have e := done_sp t a
  refine ⟨dp.keep (by omega) hd (fun x hx hb => Startup.outside t a x (Or.inr (by omega))),
    inputs_of_parts ⟨?_, ?_⟩ ?_ ?_, ?_, ?_⟩
  · exact (Startup.outside t a 0x10#64 (Or.inl (by decide))).trans sd.1
  · exact (Startup.outside t a 0x18#64 (Or.inl (by decide))).trans sd.2
  · unfold FieldTree.Sr.StackMS at st ⊢
    rw [e]
    exact st
  · rw [e]
    exact sr
  · rw [e]
    exact up
  · rw [e]
    exact lo

/-- **The `guard` field of `Links`** for `P v a := P2754 seed`, with the facts at the entry of the loop, `entry`, as the named hypothesis. -/
theorem guard_2754 {A : Type} (seed : BitVec 128) (d : Startup.Plan A) {s : MachineState}
    {top : A → MachineState → Prop}
    (entry : ∀ v u, Startup.Pass s u (d.left v) (d.right v) → top v u → SignEntry seed (Startup.st10 u)) :
    ∀ v u, Startup.Pass s u (d.left v) (d.right v) → top v u → ∀ t,
      Startup.Loaded (Startup.st10 u) t (d.left v) (d.right v) → ∀ a, P2754 seed (Startup.done t a) :=
  fun v u hp ht t L a => keepsGuard_done seed t a (P2754_of_loaded (entry v u hp ht) L)

/-- The register facts that the top-tree run does not state: at its exit state `u` the program counter and the stack pointer. -/
def TopExit {A : Type} (d : Startup.Plan A) (s : MachineState) (top : A → MachineState → Prop) : Prop :=
  ∀ v u, Startup.Pass s u (d.left v) (d.right v) → top v u →
    u.pc = 4136#64 ∧ u.getReg .x2 = s.getReg .x2

/-- `entry` from the facts at the start state and the top-tree exit. -/
theorem entry_2754 {A : Type} (seed : BitVec 128) (d : Startup.Plan A) {s : MachineState}
    {top : A → MachineState → Prop} (e : SignEntry seed s) (x : TopExit d s top) :
    ∀ v u, Startup.Pass s u (d.left v) (d.right v) → top v u → SignEntry seed (Startup.st10 u) := by
  intro v u hp ht
  obtain ⟨hpc, hsp⟩ := x v u hp ht
  obtain ⟨_, _, hmem, hx2⟩ := Startup.branch u hpc
  obtain ⟨hi, up, lo⟩ := e
  obtain ⟨sd, st, sr⟩ := inputs_parts hi
  have r : (Startup.st10 u).getReg .x2 = s.getReg .x2 := hx2.trans hsp
  have m : ∀ y : Word, y.toNat < 80 → (Startup.st10 u).getMem y = s.getMem y :=
    fun y hy => (congrFun hmem y).trans (hp.keepMem y (Or.inl hy))
  refine ⟨inputs_of_parts ⟨?_, ?_⟩ ?_ ?_, ?_, ?_⟩
  · exact (m 0x10#64 (by decide)).trans sd.1
  · exact (m 0x18#64 (by decide)).trans sd.2
  · unfold FieldTree.Sr.StackMS at st ⊢
    rw [r]
    exact st
  · rw [r]
    exact sr
  · rw [r]
    exact up
  · rw [r]
    exact lo

#print axioms done_sp
#print axioms keepsGuard_done
#print axioms guard_2754
#print axioms entry_2754

end Alias29.Images.Ring
