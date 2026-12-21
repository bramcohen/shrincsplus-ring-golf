import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Weighted row sums for a chain of nonnegative transfers.
The closing transfer uses one bound per column, so closing
the trace does not introduce a factor for the number of states. -/
namespace Uniform2754.GapTransfer.Cycle
noncomputable section

variable {ι : Type} [Fintype ι]

structure Section (ι : Type) where
  entry : ι → ι → ℝ
  price : ℝ
  right : ι → ℝ

def act (T : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, T i j * x j

def walk (x : ι → ℝ) : List (Section ι) → ι → ℝ
  | [] => x
  | e :: es => act e.entry (walk x es)

def cost : List (Section ι) → ℝ
  | [] => 1
  | e :: es => e.price * cost es

def checks (w : ι → ℝ) : List (Section ι) → (ι → ℝ) → Prop
  | [], v => v = w
  | e :: es, v =>
    (∀ i j, 0 ≤ e.entry i j) ∧ 0 ≤ e.price ∧
    (∀ i, act e.entry e.right i ≤ e.price * v i) ∧ checks w es e.right

theorem propagate {w v x : ι → ℝ} {es : List (Section ι)} {a : ℝ}
    (hc : checks w es v) (ha : 0 ≤ a) (hx : ∀ i, x i ≤ w i * a) :
    0 ≤ cost es ∧ ∀ i, walk x es i ≤ v i * (a * cost es) := by
  induction es generalizing v with
  | nil =>
    rw [checks] at hc
    simpa [walk,cost,hc] using hx
  | cons e es ih =>
    rw [checks] at hc
    obtain ⟨he,hp,hrow,ht⟩ := hc
    obtain ⟨hn,hw⟩ := ih ht
    refine ⟨mul_nonneg hp hn,fun i => ?_⟩
    rw [walk,cost]
    calc
      _ ≤ ∑ j, e.entry i j * (e.right j * (a * cost es)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (he i j)
      _ = act e.entry e.right i * (a * cost es) := by
        simp only [act, Finset.sum_mul, mul_assoc]
      _ ≤ e.price * v i * (a * cost es) :=
        mul_le_mul_of_nonneg_right (hrow i) (mul_nonneg ha hn)
      _ = _ := by ac_rfl

/-- Use a different scalar for each column of the closing matrix T.
The column inequalities can be checked without division. -/
theorem trace_bound {w v a : ι → ℝ} {es : List (Section ι)} {T : ι → ι → ℝ}
    {p : ℝ} (hc : checks w es v) (ha : ∀ j, 0 ≤ a j)
    (ht : ∀ i j, T i j ≤ w i * a j) (hp : ∑ j, v j * a j ≤ p) :
    (∑ j, walk (fun i => T i j) es j) ≤ p * cost es := by
  have hn := (propagate (x := fun _ => 0) hc (a := 0) le_rfl
    (by simp)).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hn)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_assoc]
  exact (propagate (x := fun i => T i j) hc (ha j) (fun i => ht i j)).2 j

#print axioms trace_bound
end
end Uniform2754.GapTransfer.Cycle
