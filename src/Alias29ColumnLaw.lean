import Alias29ColumnPublic
namespace Short2755.Primary.RootGame.Alias29.Column
open Finset ShrincsGolfCandidate.CodeW
open _root_.Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
variable {J : Type} [Fintype J] (p : Policy J)
variable (f : (J → Ans) → Ans → ℚ)
def realPay := umean (J → Ans) (fun x =>
  match p.choose (view (map decode x)) with
  | none => 0
  | some _ => umean Ans (f x))
def rootCost (x : J → Ans) := umean Root (cost reduce (f x))
def score : Table J → ℚ := cost (map decode) (rootCost f)
def projected (z : Table J) := cell p (score f) z

variable (hf : ∀ x y, 0 ≤ f x y)
include hf in
theorem rootNN (x : J → Ans) : 0 ≤ rootCost f x :=
  umean_nonneg (positive _ _ (hf x))
include hf in
theorem projNN (z : Table J) (u : ℕ) (s : Fin 5) : 0 ≤ projected p f z u s := by
  unfold projected cell
  split
  · exact le_rfl
  · dsimp only
    split
    · exact positive _ _ (rootNN f hf) _
    · exact le_rfl

def stage (x : J → Ans) :=
  match p.choose (view (map decode x)) with
  | none => 0
  | some _ => rootCost f x

theorem stageEq (z : Table J) : cost (map decode) (stage p f) z = paid p (score f) z := by
  have e (x) (hx : x ∈ pre (map decode) z) : stage p f x =
      match p.choose (view z) with
      | none => 0
      | some _ => rootCost f x := by
    unfold stage
    rw [(mem_filter.mp hx).2]
  unfold cost paid
  rw [sum_congr rfl e]
  cases p.choose (view z) <;> simp only [sum_const_zero,zero_div] <;> rfl

include hf in
theorem rawTransfer :
    realPay p f ≤ rate^Fintype.card J * rho *
      umean (Table J) (fun z => RootGame.uniform (right p z) (projected p f z)) := by
  have nn (x) : 0 ≤ stage p f x := by
    unfold stage
    split
    · exact le_rfl
    · exact rootNN f hf _
  have r := transferMany decode (stage p f) nn rate maxRatio
  rw [funext (stageEq p f),orbit] at r
  have e : realPay p f ≤ rho * umean (J → Ans) (stage p f) := by
    rw [←umean_mul_left]
    apply umean_mono
    intro x
    unfold stage
    split
    · rw [mul_zero]
    · exact transfer reduce (f x) (hf x) rho rootBound
  rw [mul_comm _ rho,mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left r (by decide +kernel : 0 ≤ rho))

#print axioms rawTransfer
end
end Short2755.Primary.RootGame.Alias29.Column
