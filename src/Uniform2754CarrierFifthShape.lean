import Uniform2754CarrierFifthRaw
import Uniform2754CarrierBinRow

/-! A canonical menu can use the sum of raw bundle prices at each
contributing shape. Extra shapes outside the menu only increase the sum. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
open Finset _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section
set_option maxHeartbeats 2200000

def rate (i t d : ℕ) (σ : Shape) := shiftPrice false (unitOf σ) i t d

theorem rate_nn (i t d : ℕ) (σ : Shape) : 0 ≤ rate i t d σ := by
  unfold rate shiftPrice
  split
  · apply div_nonneg _ (Nat.cast_nonneg _)
    simp only [localFee,unitOf,one_mul]
    exact releaseNN _ _ _
  · exact le_rfl

theorem shift_scale (w : Block) (i t d : ℕ) :
    shiftPrice false w i t d = rate i t d (shapeOf w) * massOf w := by
  unfold rate shiftPrice
  by_cases hit : i=w.survivors ∧ w.returns ≤ t ∧ t-w.returns ≤ w.departures ∧ increase w t = d
  · rw [if_pos hit,if_pos (show i=(unitOf (shapeOf w)).survivors ∧
      (unitOf (shapeOf w)).returns ≤ t ∧ t-(unitOf (shapeOf w)).returns ≤
        (unitOf (shapeOf w)).departures ∧ increase (unitOf (shapeOf w)) t = d from hit)]
    simp only [shapeOf,unitOf,localFee,massOf,Block.departures,Block.opened,release,one_mul]
    ring
  · rw [if_neg hit]
    split
    · rename_i h
      exact False.elim (hit h)
    · rw [zero_mul]

theorem shape_sum {α : Type*} (A : Finset Shape) (f : Shape → ℚ) (xs : List α)
    (g : α → Shape → ℚ) (p : α → ℚ)
    (h : ∀ x ∈ xs, (∑ σ ∈ A, f σ * g x σ) ≤ p x) :
    (∑ σ ∈ A, f σ * (xs.map fun x => g x σ).sum) ≤ (xs.map p).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

def pathMass (r : Bundle) (i k : ℕ) (ws : List ℕ) (σ : Shape) :=
  if shapeOf (r.block i k ws) = σ then massOf (r.block i k ws) else 0

def bundleMass (i : ℕ) (r : Bundle) (σ : Shape) :=
  ∑ k ∈ range (r.a+1), (r.words.map fun ws => pathMass r i k ws σ).sum

theorem bundle_le (A : Finset Shape) (i t d : ℕ) (r : Bundle) :
    (∑ σ ∈ A, rate i t d σ * bundleMass i r σ) ≤ r.physical i t d := by
  simp only [bundleMass,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  apply shape_sum A _ r.words (pathMass r i k)
  intro ws _
  simp only [pathMass,mul_ite,mul_zero,sum_ite_eq,shift_scale]
  split
  · exact le_rfl
  · exact mul_nonneg (rate_nn _ _ _ _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

#print axioms bundle_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
