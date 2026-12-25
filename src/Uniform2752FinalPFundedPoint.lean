import Uniform2752FinalPFunded
import Uniform2752FinalPPoint2752

/-! Statement and proofs; built by the lead before landing.

The numeric check `ValidAt` (Uniform2752FinalPFunded) at the 2,752 scan point `point2752` (K = 5713, `P.h = 197`), with the
old parameters `cap = 22451`, `heavy = 3200`, `lin = 40000`. It is the nine-row `decide +kernel` of the old `Funded.valid`
(Uniform2754HeaderValid.lean:17-23), with `available` taken at `cutoff point2752 = ratio point2752 * width`.

This is a numeric check at K = 5713 and it may be false. If a row fails, the failing row and the numbers that the kernel
reports are the finding, not an error in the statement.

Constants that became functions of `P`: `available P` (through `cutoff`, `meanCap`). Literals: the nine rows, `22451`, `3200`,
`40000`. Named hypotheses: none. Joint satisfiability: `ValidAt Draw2754P.Funded` at K = 4379 is the old `Funded.valid`; this file
states the same check at K = 5713. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.Funded
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)

theorem validAt_point2752 : ValidAt point2752 22451 3200 40000 := by
  intro w r h
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
#print axioms validAt_point2752
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.Funded
