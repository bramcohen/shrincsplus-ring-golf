import TrioEarlyIntegrate
import TrioEarlyCenter
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
attribute [local irreducible] shadows
variable {q : ℕ} (D : Finset (Fin q)) (p : Fin q → ℕ) (c : Fin q) (b : Bool)
def value (m : Fin q → ℕ) (c : Fin q) (b : Bool) : ℚ := (midSet D m c b).card
def draw (q : ℕ) : Batch q × Batch q ≃ (Fin q → Pair) := (Equiv.arrowProdEquivProdArrow _ _ _).symm
theorem equalDraw (a : Pair) (x t : Batch q) :
    raw D p (Function.update (draw q (x,t)) c a) = wires D (replaced D p c a) c x t := by
  funext j
  have eq : draw q (x,t) j=(x j,t j) := rfl
  by_cases hj : j=c
  · subst j
    by_cases hc : c∈D <;> simp [raw,wires,endings,back,seeds,free,replaced,hc]
  by_cases h : j∈D
  · simp [raw,wires,endings,back,seeds,free,replaced,hj,h]
  simp [raw,wires,endings,back,seeds,free,replaced,hj,h,Function.update_of_ne hj,eq,
    fromDigits,Nat.mul_comm]
theorem exchange {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    umean A (fun x => umean B (f x)) = umean B (fun y => umean A (fun x => f x y)) := by
  unfold umean
  rw [←sum_div,←sum_div,sum_comm,div_div,div_div,mul_comm]
theorem reordered :
    umean (Fin q → Pair) (fun a => (value D (raw D p a) c b)^2) =
    umean Pair (fun a => umean (Batch q) (fun x => umean (Batch q) (fun t =>
       ((mids D (replaced D p c a) c b x t).card:ℚ)^2))) := by
  rw [redraw c,exchange (fun x a => (value D (raw D p (Function.update x c a)) c b)^2)]
  apply umean_congr
  intro a
  rw [←umean_equiv (draw q),umean_prod]
  apply umean_congr
  intro x
  apply umean_congr
  intro t
  rw [equalDraw]
  rfl
theorem centerBound (hq : q=16 ∨ q=17 ∨ q=18) (hD : D.card=4) (hp : ∀ j, p j<4194304) :
    umean (Fin q → Pair) (fun a => (value D (raw D p a) c b)^2) ≤ allowance q (rand D c) b ^ 2 := by
  rw [reordered]
  apply le_trans _ (subBudget hq (rand D c) b)
  apply le_trans _ (averageLast _ _ (endStats D p c b (fun _ => 0) hD c).nn
    (startStats D p c hD 0).nn _ _ _ _ (meanL D p c b hD) (meanY D p c b hD))
  exact umean_mono fun a => sumStart D (replaced D p c a) c b hD (replacedSmall D p c a hp)
#print axioms centerBound
end Early
end Window
end
end Short2755.Primary.TrioCross
