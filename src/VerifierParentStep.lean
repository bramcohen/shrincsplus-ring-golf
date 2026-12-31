import VerifierParentBranch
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
def cycles (s : MachineState) (m : ℕ) := Order.cycles s m + 40
variable {s t : MachineState} {k : Fin 4} {i : Fin 36} {q : ℕ} {p : Pair}
theorem packet (site : Site s.pc) (e : Sibling.Entry s k i q)
  (ok : Sibling.Good (pathMod k i) q (Sibling.current s)) :
  let m := pathMod k i
  ∃ t, Steps image s (Order.count s m + 23) (Order.cycles s m + 23) t ∧
    Order.AtParent s t (Order.pair s m q) ∧ hashInput t = query s m q := by
 obtain ⟨u, steps, d⟩ := Order.read e site.reader ok
 obtain ⟨t, setup, call⟩ := d.parent_call site
 exact ⟨t, steps.trans setup, call, call.input⟩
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
theorem segment (site : Site s.pc) (e : Sibling.Entry s k i q) :
  Segment image (fun v => ∃ a, Done s v a) s 1 (cycles s (pathMod k i)) :=
 (Order.segment e site.reader).bind (b' := 1) (fun _ d => after_order site d)
#print axioms packet
#print axioms segment
end Alias29.U2752.Verifier.Parent
