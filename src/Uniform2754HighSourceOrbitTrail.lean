import Uniform2754HighSourceOrbitEdgeMap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false

def Trail : List Rolling.Step → Type
  | [] => Unit
  | S::L => EdgeTag S × Trail L

def trails : (L : List Rolling.Step) → Fintype (Trail L)
  | [] => inferInstanceAs (Fintype Unit)
  | S::L => letI := trails L; inferInstanceAs (Fintype (EdgeTag S × Trail L))
attribute [local instance] trails

def trailCost (T : Table) : (L : List Rolling.Step) → Census → Trail L → ℚ
  | [],z,_ => T z
  | S::L,z,r => edgePrice S z r.1 * trailCost T L r.1.1.val r.2

theorem trailSum (T : Table) (L : List Rolling.Step) (z : Census) :
    (∑ r : Trail L,trailCost T L z r)=Rolling.run L T z := by
  induction L generalizing z with
  | nil =>
    change (∑ _ : Unit,T z)=T z
    simp
  | cons S L ih =>
    change (∑ r : EdgeTag S × Trail L,
       edgePrice S z r.1*trailCost T L r.1.1.val r.2)=roll S (Rolling.run L T) z
    rw [Fintype.sum_prod_type]
    simp_rw [←mul_sum,ih]
    exact edgeMap S z (Rolling.run L T)

theorem trailPositive (T : Table) (ok : good T) (L : List Rolling.Step) (z : Census) (r : Trail L) :
    0≤trailCost T L z r := by
  induction L generalizing z with
  | nil => exact ok _
  | cons S L ih =>
    rw [trailCost]
    exact mul_nonneg (edgePositive _ _ _) (ih _ _)

#print axioms trailSum
#print axioms trailPositive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
