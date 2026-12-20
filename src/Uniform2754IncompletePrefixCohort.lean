import Uniform2754IncompletePrefixPattern
import Uniform2754IncompletePrefixOrders
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
variable {S : Finset ↥(catalog j k L q)} {u : Plan}

def labels (d : ↥(catalog j k L q)) := Uniform2754.HighSource.owners d.val.marks

theorem cohort (same : ∀ d ∈ S, plan d = u) (rate : Fin q → ℚ) (nn : ∀ i, 0 ≤ rate i) :
    ∑ d ∈ S, ∏ i ∈ labels d, rate i ≤ orderedCost univ rate u.pattern.degree := by
  refine orderSum S _ labels (fun d => Uniform2754.HighSource.names d.val.marks)
    rate nn ?_ ?_
  · intro d hd
    have n : (labels d).card = u.pattern.degree :=
      congrArg (fun z : Plan => z.pattern.degree) (same d hd)
    exact ⟨n,nameKeys d.val.marks n⟩
  intro d hd e he eq
  exact reconstruct ((same d hd).trans (same e he).symm) eq

theorem aggregate {ι : Type} [Fintype ι] (same : ∀ d ∈ S, plan d = u)
    (rate : ι → Fin q → ℚ) (nn : ∀ x i, 0 ≤ rate x i)
    (mass : ι → ℚ) (pos : ∀ x, 0 ≤ mass x) :
    ∑ d ∈ S, ∑ x, mass x * ∏ i ∈ labels d, rate x i ≤
      ∑ x, mass x * orderedCost univ (rate x) u.pattern.degree := by
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (cohort same _ (nn x)) (pos x)

#print axioms aggregate
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
