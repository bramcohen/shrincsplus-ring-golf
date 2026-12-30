import HeavyMiddleRound2752
import Uniform2752MarkedBrackets

namespace Uniform2752.Heavy.Middle
open Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {I L : Type} [Fintype I] [Fintype L] {n : ℕ}

def previous (D : Finset ℕ) (e : ℕ) :=
  let A := D.filter (· < e)
  if h : A.Nonempty then some (A.max' h) else none

def directedValue (B : Fin n → Stage I L) (s t : Vec I × Vec I) (r : ℚ → ℚ) (e : ℕ) :=
  pair s (evaluate r (List.ofFn fun i => limited (B i) e) t)

def difference (B : Fin n → Stage I L) (s t : Vec I × Vec I) (D : Finset ℕ) (e : ℕ) :=
  directedValue B s t up e -
    ((previous D e).map (directedValue B s t down)).getD 0

theorem limited_good (b : Stage I L) (h : ∀ l, Good (b l).action) (e : ℕ) :
    Good (limited b e) :=
  fun i j => ⟨sum_nonneg (fun l _ => (h l i j).1),sum_nonneg (fun l _ => (h l i j).2)⟩

theorem cumulative_bounds (B : Fin n → Stage I L) (s t : Vec I × Vec I)
    (hs : 0 ≤ s) (ok : ∀ i l, Good (B i l).action) (e : ℕ) :
    directedValue B s t down e ≤ MiddleBand.cumulative univ (maximum B) (path B s t) e ∧
    MiddleBand.cumulative univ (maximum B) (path B s t) e ≤ directedValue B s t up e := by
  have eq : MiddleBand.cumulative univ (maximum B) (path B s t) e = capped B s t e := by
    rw [MiddleBand.cumulative,sum_filter,path_sum]
  rw [eq]
  have h := directed (List.ofFn fun i => limited (B i) e) t (by
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact limited_good _ (ok i) e)
  exact ⟨pair_mono s hs h.1,pair_mono s hs h.2⟩

theorem exact_bracket (B : Fin n → Stage I L) (s t : Vec I × Vec I)
    (hs : 0 ≤ s) (ok : ∀ i l, Good (B i l).action) (D : Finset ℕ) (e : ℕ) :
    (∑ f ∈ univ.filter (fun f => MiddleBand.bracket D (maximum B f) e), path B s t f) ≤
      difference B s t D e := by
  have h := cumulative_bounds B s t hs ok
  let A := D.filter (· < e)
  by_cases ha : A.Nonempty
  · obtain ⟨mem,lt⟩ := mem_filter.mp (A.max'_mem ha)
    have last : ∀ f ∈ D, f < e → f ≤ A.max' ha :=
      fun f hf he => le_max' A f (mem_filter.mpr ⟨hf,he⟩)
    rw [MiddleBand.bracket_sum _ _ _ mem lt last]
    have prev : previous D e = some (A.max' ha) := dif_pos ha
    rw [difference,prev]
    exact bracket (h e).2 (h _).1
  · have first : ∀ f ∈ D, e ≤ f :=
      fun f hf => le_of_not_gt (fun he => ha ⟨f,mem_filter.mpr ⟨hf,he⟩⟩)
    rw [MiddleBand.first_bracket_sum _ _ _ first]
    have prev : previous D e = none := dif_neg ha
    simpa [difference,prev] using (h e).2

#print axioms limited_good
#print axioms cumulative_bounds
#print axioms exact_bracket
end
end Uniform2752.Heavy.Middle
