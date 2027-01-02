import VerifierParentBranch

/-! A complete iteration from the first sibling load through the
conditional jump, with its actual oracle call and two cost views. -/
namespace Alias29.U2752.Verifier.Parent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Keygen.RootPackets (Pair)
open Wire (pathMod)
set_option autoImplicit false

def query (s : MachineState) (m q : ℕ) : Query :=
  mkQuery 1 le_rfl (Order.words s (Order.pair s m q))

def count (s : MachineState) (m : ℕ) := Order.count s m + 38
def cycles (s : MachineState) (m : ℕ) := Order.cycles s m + 40

variable {s t : MachineState} {k : Fin 4} {i : Fin 36} {q : ℕ} {p : Pair}

/-- On a valid low part the reader reaches exactly one HASH. -/
theorem packet (site : Site s.pc) (e : Sibling.Entry s k i q)
    (ok : Sibling.Good (pathMod k i) q (Sibling.current s)) :
    let m := pathMod k i
    ∃ t, Steps image s (Order.count s m + 23) (Order.cycles s m + 23) t ∧
      Order.AtParent s t (Order.pair s m q) ∧ hashInput t = query s m q := by
  obtain ⟨u, steps, d⟩ := Order.read e site.reader ok
  obtain ⟨t, setup, call⟩ := d.parent_call site
  exact ⟨t, steps.trans setup, call, call.input⟩

/-- One exact query and the reduced node for each answer. The
simulation charges the HASH and all ordinary instructions. -/
theorem sim (site : Site s.pc) (e : Sibling.Entry s k i q)
    (ok : Sibling.Good (pathMod k i) q (Sibling.current s)) :
    let m := pathMod k i
    SimRun image s (hQuery (query s m q)) (count s m) (fun v a c =>
      Done s v a ∧ c = ⟨count s m, cycles s m + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  obtain ⟨_, before, call, eq⟩ := packet site e ok
  have first := SimRun.steps_then before (SimRun.of_hash call.op call.mode call.valid eq)
  refine SimRun.then_steps_var (M := 14) first ?_
  rintro _ a _ ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ _
  obtain ⟨v, run, out⟩ := resume site call a
  exact ⟨14, 17, v, le_rfl, run, out, rfl⟩

private theorem after_order (site : Site s.pc) (d : Order.Done s t p) :
    Segment image (fun v => ∃ a, Done s v a) t 1 40 := by
  obtain ⟨u, setup, call⟩ := d.parent_call site
  have hash : Segment image (fun v => ∃ a, Done s v a) u ((hashInput u).blocks + 0) 17 := by
    refine .hash call.op call.mode call.valid ?_
    intro a
    obtain ⟨_, run, out⟩ := resume site call a
    exact .steps run (.next ⟨a, out⟩)
  rw [call.input] at hash
  exact .steps setup hash

/-- The reader may reject before any HASH. This bound works for
arbitrary answers and requires no successful decode premise. -/
theorem segment (site : Site s.pc) (e : Sibling.Entry s k i q) :
    Segment image (fun v => ∃ a, Done s v a) s 1 (cycles s (pathMod k i)) :=
  (Order.segment e site.reader).bind (b' := 1) (fun _ d => after_order site d)

theorem cycles_le (s : MachineState) (m : ℕ) : cycles s m ≤ 140 := by
  unfold cycles Order.cycles Sibling.cycles Order.cost
  split_ifs <;> decide

end Alias29.U2752.Verifier.Parent
