import Uniform2754OrderedLaneFold
import Uniform2754OrderedAssignFee
namespace Uniform2754.OrderedAssign.Placement
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {m : ℕ}

def laneWeights (lag m r gen : ℕ) : Weight :=
  fun l => if l=0 then 1 else
    laneFee (if r=0 then 9 else 10) lag (4*l.val) (gen + if r+1=m then 1 else 0)

def price (P : ℕ → ℚ) (q k m A B C D : ℕ) : Pay :=
  fun i j h =>
    let f := assignCount A B C i j
    assignFee (P f) B C D i j h (freeSlots q k m f)

def rows (P : ℕ → ℚ) (q k m A B C D lag : ℕ) (gen : Fin m → ℕ) :=
  roll m (fun i => laneWeights lag m i.val (gen i)) (price P q k m A B C D) 0 0 0

/-- Exact expansion with one role per chosen lane and injective assignments in each lane. -/
theorem expand (P : ℕ → ℚ) (q k A B C D lag : ℕ) (gen : Fin m → ℕ) :
    rows P q k m A B C D lag gen =
    ∑ a : Plan m,
      let f := assignCount A B C (count a 1) (count a 2)
      let n := freeSlots q k m f
      (∏ r, laneWeights lag m r.val (gen r) (a r)) *
        ∑ _ : Choices a B C D n, P f / 2048^(D-count a 3) := by
  rw [rows,exact_roll,eval]
  apply sum_congr rfl
  intro a _
  simp only [zero_add,charge,price]

theorem paid (P : ℕ → ℚ) (q k A B C D lag : ℕ) (gen : Fin m → ℕ)
    (F : ∀ a : Plan m, Choices a B C D
      (freeSlots q k m (assignCount A B C (count a 1) (count a 2))) → ℚ)
    (bound : ∀ a c, F a c ≤ (∏ r, laneWeights lag m r.val (gen r) (a r)) *
      (P (assignCount A B C (count a 1) (count a 2)) / 2048^(D-count a 3))) :
    (∑ a : Plan m, ∑ c, F a c) ≤ rows P q k m A B C D lag gen := by
  rw [expand]
  apply sum_le_sum
  intro a _
  dsimp only
  rw [mul_sum]
  exact sum_le_sum fun c _ => bound a c
#print axioms paid
end
end Uniform2754.OrderedAssign.Placement
