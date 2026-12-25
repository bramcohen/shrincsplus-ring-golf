import Alias29Rv
import Alias29ColumnContest
namespace Alias29.U2754.Images.Kept.Screen.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option Elab.async false
set_option maxHeartbeats 160000
set_option maxRecDepth 2600
attribute [local irreducible] Riscv.execute

/-- Execution segment for a fixed answer function. Ordinary cycles and
single-block queries are recorded separately. No closure assumption on
the values returned by an oracle is needed to compose segments. -/
def Segment (im : Image) (h : Hash) (s t : MachineState) (k c q : ℕ) : Prop :=
  ∀ f, evalWithAnswerFn h (Riscv.execute im (f+k) s) =
        (evalWithAnswerFn h (Riscv.execute im f t)).charge (c + 130*q) q ∧
    calls h (Riscv.execute im (f+k) s) = q + calls h (Riscv.execute im f t)

namespace Segment
variable {im : Image} {h : Hash} {s t u : MachineState} {k c q l d r : ℕ}

theorem steps (a : Steps im s k c t) : Segment im h s t k c 0 := by
  intro f
  rw [a.execute f,evalWithAnswerFn_map,calls_map]
  simp

theorem append (a : Segment im h s t k c q) (b : Segment im h t u l d r) :
    Segment im h s u (k+l) (c+d) (q+r) := by
  intro f
  rw [show f+(k+l)=f+l+k by omega,(a (f+l)).1,(a (f+l)).2,(b f).1,(b f).2,
      charge_charge,show c+130*q+(d+130*r)=c+d+130*(q+r) by omega,Nat.add_assoc q]
  exact ⟨rfl,rfl⟩

theorem query (hf : fetch im s = some (.base .ECALL)) (ht : s.getReg .x5 = 0)
    (hv : hashArgumentsValid s = true) (one : (hashInput s).blocks = 1) :
    Segment im h s (writeHash s (h (hashInput s))) 1 0 1 := by
  intro f
  rw [execute_hash f hf ht hv,evalWithAnswerFn_bind,calls_bind,
    evalWithAnswerFn_map,calls_map,one]
  exact ⟨rfl,rfl⟩

#print axioms steps
#print axioms append
#print axioms query
end Segment
end Alias29.U2754.Images.Kept.Screen.Machine
