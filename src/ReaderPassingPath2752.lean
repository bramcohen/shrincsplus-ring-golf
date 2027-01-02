import ReaderPassingLayer2752

/-! Query sequence on successful split paths. See ReaderPassingQueries2752. -/
namespace Alias29.U2752.Verifier.TreeHead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open PathBudget (Tree Prepared First AtReader leafIndex treeKind shallow setupCost)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
variable {s u v : MachineState} {k l : Fin 4} {sig : Wire.Sig2752 k}
  {lf tree : Word} {x y z : BitVec 128}
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease

theorem head_calls (r : Tree s sig l) (a : Inputs s lf tree x y) (h : Hash) :
    ∃ v, Done s v sig l lf tree (result h k l lf tree x y) ∧
      PrefixCalls h image s v [query k l lf tree x y] := by
  obtain ⟨u,setup,p⟩ := r.setup
  obtain ⟨t,st,op,mode,valid,_,eq,next⟩ := PathBudget.first_steps p.pc
  have call := hash_calls h op mode valid
  rw [eq,a.packet p] at call
  obtain ⟨v,tail,f⟩ := next (h (query k l lf tree x y))
  exact ⟨v,finish r a p f,(steps_calls h (setup.trans st)).trans
    (call.trans (steps_calls h tail))⟩

#print axioms head_calls
end Alias29.U2752.Verifier.TreeHead
namespace Alias29.U2752.Verifier.PathFold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Wire (pathMod)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {k : Fin 4}
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair)
open OracleComp
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open PathBudget (start repeats AtReader)
variable {s t z : MachineState} {kind tree dir height : Word} {x y : BitVec 128}
  {sig : Wire.Sig2752 k} {i : Fin 36} {n : ℕ} {l : Fin 4}

def foldCalls (h : Hash) (sig : Wire.Sig2752 k) (kind tree : Word) :
    ℕ → Fin 36 → Word → Word → BitVec 128 → List Query
  | 0, _, _, _, _ => []
  | n+1, i, dir, height, x =>
    if valid sig i x then
      let q := query sig kind tree i dir height x
      q :: foldCalls h sig kind tree n (i+1) (dir >>> 1) (height+1) (PathMerge.parent (h q))
    else []

theorem merge_calls (h : Hash) (a : NodeAt s kind tree dir height x)
    (r : Parent.Ready s sig i n) (ok : valid sig i x) :
    ∃ t, Parent.Done s t (h (query sig kind tree i dir height x)) ∧
      PrefixCalls h image s t [query sig kind tree i dir height x] := by
  obtain ⟨u, step, call, eq⟩ := Parent.packet r.site r.entry (by rw [a.current]; exact ok)
  have pair : Order.pair s (pathMod k i) (sig.path i).val = children sig i dir x := by
    rw [Order.pair, a.current, a.dir, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  rw [Parent.query, pair, a.packet] at eq
  change hashInput u = query sig kind tree i dir height x at eq
  have ask := hash_calls h call.op call.mode call.valid
  rw [eq] at ask
  obtain ⟨t, reply, done⟩ := Parent.resume r.site call (h (query sig kind tree i dir height x))
  exact ⟨t,done,(steps_calls h step).trans (ask.trans (steps_calls h reply))⟩

theorem loop_calls (h : Hash) (a : NodeAt s kind tree dir height x)
    (r : Parent.Ready s sig i (n+1))
    (ok : (eval h sig kind tree (n+1) i dir height x).node = some y) :
    ∃ t, Parent.Complete s t sig i (n+1) ∧ t.getReg .x21 ++ t.getReg .x20 = y ∧
      PrefixCalls h image s t (foldCalls h sig kind tree (n+1) i dir height x) := by
  induction n generalizing s i dir height x with
  | zero =>
    by_cases hv : valid sig i x
    · rw [eval,if_pos hv] at ok
      rw [foldCalls,if_pos hv]
      obtain ⟨t,d,run⟩ := merge_calls h a r hv
      exact ⟨t,Parent.finish_one r d,d.node.trans (Option.some.inj ok),run⟩
    · simp [eval,hv,rejected] at ok
  | succ n ih =>
    by_cases hv : valid sig i x
    · rw [eval,if_pos hv] at ok
      rw [foldCalls,if_pos hv]
      obtain ⟨t,d,run⟩ := merge_calls h a r hv
      obtain ⟨_,next⟩ := r.repeat d
      obtain ⟨u,c,node,path⟩ := ih (a.next d) next ok
      exact ⟨u,Parent.prepend r d c,node,run.trans path⟩
    · simp [eval,hv,rejected] at ok

theorem layer_calls (h : Hash) (r : AtReader z s sig l) (a : NodeAt s kind tree dir height x)
    (ok : (layer h sig l kind tree dir height x).node = some y) :
    ∃ t, Done z s t sig l kind tree dir y ∧ PrefixCalls h image s t
      (foldCalls h sig kind tree (repeats k l.succ) (start k l.succ) dir height x) := by
  obtain ⟨t,c,node,path⟩ := loop_calls h a r.ready ok
  refine ⟨t, ⟨c, ?_, ?_, ?_, (c.regs _ (by decide)).trans r.control,
    fun w hw => (c.mem w hw).trans (r.mem w hw)⟩, path⟩
  · rw [c.pc, r.pc]
    rfl
  · exact ⟨(c.regs _ (by decide)).trans a.kind, (c.regs _ (by decide)).trans a.tree,
      by rw [c.index, a.dir, repeats], c.height.trans (c.regs _ (by decide)), node⟩
  · rw [c.regs _ (by decide), r.layer]

#print axioms merge_calls
#print axioms loop_calls
#print axioms layer_calls
end Alias29.U2752.Verifier.PathFold
