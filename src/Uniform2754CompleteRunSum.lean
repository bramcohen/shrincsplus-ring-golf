import Uniform2754CompleteRunFold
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

def weightLists (w : Run → ℚ) (σ : CarrierAccept.Shape) :=
  iterateRuns w true
    (iterateRuns w false (fun k => if k = σ.2.2.1 then 1 else 0) σ.2.1) σ.1 0

theorem runPairSum (w : Run → ℚ) (σ : CarrierAccept.Shape) :
    (∑ l ∈ rankSupport σ, ((l.1 ++ l.2).map w).prod) = weightLists w σ := by
  rw [rankSupport,sum_filter,sum_product,weightLists,← runsSum]
  refine sum_congr rfl fun u _ => ?_
  rw [runValue,← runsSum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [List.filter_append,List.length_append,List.map_append,List.prod_append,
    runValue,Nat.zero_add,mul_ite,mul_one,mul_zero]
  rfl

theorem wordsLength {c : Bool} {l : List Run} {k : ℕ} (h : l ∈ wordsFor c k) :
    l.length = k := by
  induction k generalizing l with
  | zero => simp [wordsFor] at h; simp [h]
  | succ k ih =>
    obtain ⟨⟨r,u⟩,m,rfl⟩ := mem_image.mp h
    exact congrArg Nat.succ (ih (mem_product.mp m).2)

theorem sizesOfWords {w : RankWord} (h : w ∈ rankSupport σ) :
    w.1.length = σ.1 ∧ w.2.length = σ.2.1 := by
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp h).1
  exact ⟨wordsLength a,wordsLength b⟩

#print axioms runPairSum

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
