import Uniform2754HighSourceOrderedEventOrdGasFamilies

/-! The state at a date can retain hidden requests as well as marks.
The last two dates are summed jointly. Only the visible slices are
used to distinguish histories. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

structure RequestChain (σ : Type) where
  states : ℕ → Finset σ
  visible : σ → Slice
  initial : σ → ℝ
  edge : ℕ → σ → σ → ℝ
  finish : σ → Slice → ℝ
  initial_nn : ∀ x, 0 ≤ initial x
  edge_nn : ∀ t x y, 0 ≤ edge t x y
  finish_nn : ∀ x U, 0 ≤ finish x U

namespace RequestChain
variable {σ ι : Type} (C : RequestChain σ)

/-- At date t the current request state is x. After n ordinary
transfers, finish sums the last step with a specified final slice. -/
def follow (f : ℕ → Slice) : ℕ → ℕ → σ → ℝ
  | 0, t, x => if f t = C.visible x then C.finish x (f (t+1)) else 0
  | n+1, t, x => if f t = C.visible x then
      ∑ y ∈ C.states (t+1), C.edge t x y * follow f n (t+1) y else 0

def total : ℕ → ℕ → σ → ℝ
  | 0, _, x => ∑ U, C.finish x U
  | n+1, t, x => ∑ y ∈ C.states (t+1), C.edge t x y * total n (t+1) y

def mass (n : ℕ) (f : ℕ → Slice) : ℝ :=
  ∑ x ∈ C.states 10, C.initial x * C.follow f n 10 x

theorem total_nn (n t : ℕ) (x : σ) : 0 ≤ C.total n t x := by
  induction n generalizing t x with
  | zero => exact sum_nonneg fun U _ => C.finish_nn x U
  | succ n ih => exact sum_nonneg fun y _ => mul_nonneg (C.edge_nn _ _ _) (ih _ _)

theorem follow_le (f : ι → ℕ → Slice) (n s : ℕ) (F : Finset ι) (x : σ)
    (sep : Schedule.Separate f F (n+2) s) :
    ∑ i ∈ F, C.follow (f i) n (s+1) x ≤ C.total n (s+1) x := by
  induction n generalizing F s x with
  | zero =>
    simp only [follow, total, ← sum_filter]
    let G := F.filter fun i => f i (s+1) = C.visible x
    have hi : Set.InjOn (fun i => f i (s+1+1)) G := by
      intro i hi j hj he
      obtain ⟨hi, ei⟩ := mem_filter.mp hi
      obtain ⟨hj, ej⟩ := mem_filter.mp hj
      apply sep i hi j hj
      intro t ht hu
      rcases show t = s+1 ∨ t = s+1+1 by omega with rfl|rfl
      · exact ei.trans ej.symm
      · exact he
    have h := sum_image (f := C.finish x) hi
    rw [← h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun U _ _ => C.finish_nn x U
  | succ n ih =>
    simp only [follow, total, ← sum_filter]
    let G := F.filter fun i => f i (s+1) = C.visible x
    have hs : Schedule.Separate f G (n+2) (s+1) := by
      intro i hi j hj he
      obtain ⟨hi, ei⟩ := mem_filter.mp hi
      obtain ⟨hj, ej⟩ := mem_filter.mp hj
      apply sep i hi j hj
      intro t ht hu
      by_cases h : t = s+1
      · subst t
        exact ei.trans ej.symm
      exact he t (by omega) (by omega)
    rw [sum_comm]
    refine sum_le_sum fun y hy => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ih _ G y hs) (C.edge_nn _ _ _)

theorem mass_le (f : ι → ℕ → Slice) (n : ℕ) (F : Finset ι)
    (sep : Schedule.Separate f F (n+2) 9) :
    ∑ i ∈ F, C.mass n (f i) ≤ ∑ x ∈ C.states 10, C.initial x * C.total n 10 x := by
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (C.follow_le f n 9 F x sep) (C.initial_nn x)

#print axioms mass_le
end RequestChain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
