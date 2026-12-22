import Uniform2754CompleteRankSupport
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

def runValue (w : Run → ℚ) (E : ℕ → ℚ) (k : ℕ) (l : List Run) :=
  (l.map w).prod * E (k + (l.filter (fun r => (r.atSlot 3).live)).length)

def sideRate (w : Run → ℚ) (c b : Bool) :=
  ∑ r ∈ (choicesFor c).filter (fun r => (r.atSlot 3).live = b), w r

def oneStep (w : Run → ℚ) (c : Bool) (E : ℕ → ℚ) (k : ℕ) :=
  sideRate w c false * E k + sideRate w c true * E (k+1)

def iterateRuns (w : Run → ℚ) (c : Bool) (E : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0 => E
  | j+1 => oneStep w c (iterateRuns w c E j)

theorem splitStep (w : Run → ℚ) (c : Bool) (E : ℕ → ℚ) (k : ℕ) :
    (∑ r ∈ choicesFor c, w r * E (if (r.atSlot 3).live then k+1 else k)) =
      oneStep w c E k := by
  simp only [oneStep,sideRate,sum_mul,sum_filter,ite_mul,zero_mul,←sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  cases (r.atSlot 3).live <;> simp

theorem runValue_cons (w : Run → ℚ) (E : ℕ → ℚ) (k : ℕ) (r : Run) (l : List Run) :
    runValue w E k (r::l) =
      w r * runValue w E (if (r.atSlot 3).live then k+1 else k) l := by
  unfold runValue
  cases h : (r.atSlot 3).live <;> simp [h,mul_assoc,Nat.add_assoc,Nat.add_comm]

theorem runsSum (w : Run → ℚ) (E : ℕ → ℚ) (c : Bool) (a k : ℕ) :
    (∑ l ∈ wordsFor c a, runValue w E k l) = iterateRuns w c E a k := by
  induction a generalizing k with
  | zero => simp [wordsFor,runValue,iterateRuns]
  | succ a ih =>
    have inj : Function.Injective (fun p : Run × List Run => p.1::p.2) := by
      rintro ⟨_,_⟩ ⟨_,_⟩ h
      simpa using h
    rw [wordsFor,sum_image inj.injOn,sum_product,iterateRuns,←splitStep]
    refine sum_congr rfl fun r _ => ?_
    simp only [runValue_cons,←mul_sum,ih]

#print axioms runsSum

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
