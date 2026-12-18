import Uniform2754OrdinaryHistoryProbeTreeRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

include lo hi keep in
theorem replaceOne (tot : ∑ i,v i=1) (w : Path) (r : ℕ)
    (other : ∀ ys,Probe.later t ys ∉ R) (b : ℚ) :
    roll t r (fun U d => charge j0 v ranks S w c j r (R ∪ U) (b+d)) =
      ∑ U ∈ (words (45-t)).powerset,(-1:ℚ)^U.card *
        charge j0 v ranks S w c j r (R ∪ family t U) b := by
  refine rollEq t r _ (fun U => charge j0 v ranks S w c j r (R ∪ family t U) b) ?_ ?_
  · intro x hx k i _ _
    have e (m : ℕ) : b+((m:ℚ)-i) = b-i+m := by ring
    simp only [e]
    exact shift v ranks c j lo hi keep R j0 tot w r other (b-i) hx
  intro x _
  simp only [charge,←add_assoc (Center.margin j0 v S w ranks (R ∪ family t (paths x))) b]
  exact delta _ _ _ _

theorem rollSum {Z : Type} (A : Finset Z) (m : Z → ℚ) (t r : ℕ)
    (K : Z → Finset Probe → ℚ → ℚ) :
    roll t r (fun U d => ∑ z ∈ A,m z * K z U d) =
      ∑ z ∈ A,m z * roll t r (K z) := by
  unfold roll
  rw [runEq]
  simp only [aggregate,unit,single,mul_sum]
  rw [sum_comm (s:=A)]
  apply sum_congr rfl
  intro k _
  rw [sum_comm (s:=A)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s:=A)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  ring
#print axioms replaceOne
#print axioms rollSum
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
