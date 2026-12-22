import Uniform2754CompleteRunSum
import Uniform2754CompleteCumulative
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

theorem paddedProd (n : ℕ) (w : RankWord) (h : w.1.length + w.2.length ≤ n)
    (f : Run → ℚ) (dark : f .dark = 1) :
    (∏ i, f (runVector n (padded n w) i)) = ((w.1 ++ w.2).map f).prod := by
  have len : (padded n w).length = n := by
    simp only [padded,List.length_append,List.length_replicate]
    omega
  have e (l : List Run) (u : l.length = n) :
      (∏ i, f (runVector n l i)) = (l.map f).prod := by
    subst n
    have eq : runVector l.length l = l.get := by funext i; simp [runVector]
    have a : (List.ofFn l.get).map f = l.map f := by rw [List.ofFn_get]
    rw [eq,←a,List.map_ofFn,List.prod_ofFn]
    rfl
  rw [e _ len]
  simp [padded,dark]

/-- A cumulative rank coefficient needs only four single-helper rates per
target rank, irrespective of the number of helpers. -/
def moment (j : Fin 11) (D : Finset (Fin 4)) (σ : CarrierAccept.Shape) :=
  avg (fun y => weightLists (quietPart j D y) σ) / σ.2.1.factorial

theorem rankMoment (n d : ℕ) (h : d/4 < 11) (D : Finset (Fin 4))
    (σ : CarrierAccept.Shape) (sz : σ.1+σ.2.1 ≤ n) :
    (∑ m ∈ above D, (rankPoly n d σ m).value) = moment ⟨d/4,h⟩ D σ := by
  simp only [Polynomial.value,rankPoly,rankBody]
  rw [sum_comm,moment]
  simp only [← sum_div]
  congr 1
  simp_rw [cumulativeRanks d h]
  unfold avg
  rw [← sum_div,sum_comm]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  dsimp only
  rw [←runPairSum]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨a,b⟩ := sizesOfWords hw
  exact paddedProd n w (by omega) _ (darkPart _ _ _)

#print axioms rankMoment

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
