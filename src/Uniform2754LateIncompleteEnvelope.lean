import Uniform2754LateIncompleteBudget
import Uniform2753CensusMoment

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset PooledRows Ordered.Census
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

open Reentry.Uniform2754.HighSource.LateCount.Full

/-- The actual census suffices. A pricing method may bound the weighted sum
directly, without producing a separate numerical cap for every profile. -/
def openMoment (j : Fin 44) (c : Cell) : ℕ → ℚ :=
  Reentry.Uniform2754.HighSource.LateCount.Full.total
    (Reentry.Uniform2754.HighSource.LateCount.Full.grid (c.2.val+1))
    (Reentry.Uniform2754.HighSource.LateCount.Full.census c.1 (Nat.succ_pos c.2.val) j.isLt)
    c.1 (c.2.val+1) j.val

def OpenEnvelope (j : Fin 44) : Prop :=
  ∀ d ≤ 28, fullEnvelope j.val (openMoment j) d * 134^d ≤ openCap j.val

theorem openCovered (j : Fin 44) (h : OpenEnvelope j) :
    ∀ g ∈ Icc 1 28, Covered j.val g (simplePrice (openCap j.val) g) := by
  refine geometricOpen j.val (openMoment j) ?_ (openCap j.val) ?_ h
  · intro c _ g _
    exact censusMoment c j.val g j.isLt _ fun _ _ => le_rfl
  unfold openCap
  split <;> positivity

theorem incomplete_of_envelopes (a : OpenEnvelope 32) (b : OpenEnvelope 33) :
    pooled incomplete ≤ (384789314 : ℚ) := by
  apply incompleteBudget
  intro j hj
  simp only [mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact openCovered 32 a
  exact openCovered 33 b

#print axioms incomplete_of_envelopes
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
