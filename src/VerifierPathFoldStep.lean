import VerifierPathFoldModel
import VerifierUnaryReply

/-! Relate one reader to its pure query. An invalid split can end
execution at the reader's ECALL before sending a parent query. -/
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

/-- The wires of the running node at the repeating reader. -/
structure NodeAt (s : MachineState) (kind tree dir height : Word) (x : BitVec 128) : Prop where
  kind : s.getReg .x26 = kind
  tree : s.getReg .x27 = tree
  dir : s.getReg .x22 = dir
  height : s.getReg .x28 = height
  node : s.getReg .x21 ++ s.getReg .x20 = x

variable {s t : MachineState} {kind tree dir height : Word} {x : BitVec 128}
  {sig : Wire.Sig2752 k} {i : Fin 36} {n : ℕ}

theorem NodeAt.current (a : NodeAt s kind tree dir height x) :
    Sibling.current s = x.toNat := by
  rw [← a.node, BitVec.toNat_append, Nat.or_comm, nat_lor_eq_add_of_shift (s.getReg .x20).isLt,
    Nat.mul_comm]
  rfl

theorem NodeAt.packet (a : NodeAt s kind tree dir height x) (p : Pair) :
    Order.words s p = words kind tree dir height p := by
  funext j
  match j with
  | 0 => change Order.header s = _; rw [Order.header, a.kind, a.dir, a.height]; rfl
  | 1 => exact a.tree
  | 2 | 3 | 4 | 5 | _+6 => rfl

theorem NodeAt.next (a : NodeAt s kind tree dir height x) {v : BitVec 256}
    (d : Parent.Done s t v) :
    NodeAt t kind tree (dir >>> 1) (height+1) (PathMerge.parent v) :=
  ⟨(d.regs _ (by decide)).trans a.kind, (d.regs _ (by decide)).trans a.tree,
    by rw [d.index, a.dir], by rw [d.height, a.height], d.node⟩

/-- One successful parent edge, including the pre-call and reply steps. -/
theorem merge (h : Hash) (a : NodeAt s kind tree dir height x)
    (r : Parent.Ready s sig i n) (ok : valid sig i x) :
    let m := pathMod k i
    ∃ t, Parent.Done s t (h (query sig kind tree i dir height x)) ∧
      Unary.Run h s t (edgeSteps m dir) (edgeCost m dir) 1 := by
  obtain ⟨u, step, call, eq⟩ := Parent.packet r.site r.entry (by rw [a.current]; exact ok)
  have pair : Order.pair s (pathMod k i) (sig.path i).val = children sig i dir x := by
    rw [Order.pair, a.current, a.dir, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  rw [Parent.query, pair, a.packet] at eq
  change hashInput u = query sig kind tree i dir height x at eq
  have ask := Unary.Run.hash h call.op call.mode call.valid (by rw [call.input]; rfl)
  rw [eq] at ask
  obtain ⟨t, reply, done⟩ := Parent.resume r.site call (h (query sig kind tree i dir height x))
  have run := ((Unary.Run.steps h step).trans ask).trans (Unary.Run.steps h reply)
  rw [Order.count, Order.cycles, a.dir] at run
  exact ⟨t, done, run⟩

/-- Exact failure for every amount of trailing fuel, plus the bound
for executions with less fuel than the rejecting trace. -/
structure Halt (h : Hash) (s : MachineState) (steps ordinary blocks : ℕ) : Prop where
  segment : FixedSegment image h (fun _ => False) s blocks ordinary
  execute : ∃ t, t.pc = 11444 ∧ t.getReg .x10 = 1 ∧
    ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + steps) s) =
      ⟨.failure, t, ordinary + 130*blocks, blocks⟩

theorem reject (h : Hash) (pc : s.pc = 11264) (a : NodeAt s kind tree dir height x)
    (r : Parent.Ready s sig i n) (bad : ¬ valid sig i x) : Halt h s 46 91 0 := by
  obtain ⟨t, denied⟩ := r.entry.reject r.site.reader.code (by rw [a.current]; exact bad)
  refine ⟨.closed (.steps denied.steps (.stop denied.halt (by rw [denied.mode]; rfl))),
    t, by rw [denied.pc, pc]; rfl, denied.status, ?_⟩
  intro fuel
  rw [denied.execute, evalWithAnswerFn_pure]

theorem Halt.prepend {h : Hash} {j c b l d m : ℕ} (halt : Halt h t j c b)
    (run : Unary.Run h s t l d m) : Halt h s (l+j) (d+c) (m+b) := by
  obtain ⟨u, pc, code, stop⟩ := halt.execute
  refine ⟨run.segment.bind (by rintro _ rfl; exact halt.segment), u, pc, code, ?_⟩
  intro fuel
  rw [show fuel+(l+j) = fuel+j+l by omega, run.execute, stop]
  change (⟨.failure, u, d+130*m+(c+130*b), m+b⟩ : Execution) = _
  rw [show d+130*m+(c+130*b) = d+c+130*(m+b) by omega]

end Alias29.U2752.Verifier.PathFold
