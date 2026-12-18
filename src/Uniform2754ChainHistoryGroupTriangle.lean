import Uniform2754ChainHistoryGroupRates
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

theorem triangle (n w : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ a ∈ range (n+1), ∑ q ∈ range (w+1), f a q) =
      ∑ t ∈ range (n+w+1), ∑ q ∈ range (w+1),
        if q ≤ t ∧ t-q ≤ n then f (t-q) q else 0 := by
  let R := (range (n+1)) ×ˢ (range (w+1))
  let S := ((range (n+w+1)) ×ˢ (range (w+1))).filter (fun x => x.2 ≤ x.1 ∧ x.1-x.2 ≤ n)
  have a : (∑ x ∈ R, f x.1 x.2) = ∑ y ∈ S, f (y.1-y.2) y.2 := by
    refine sum_bij' (fun x _ => (x.1+x.2,x.2)) (fun y _ => (y.1-y.2,y.2)) ?_ ?_ ?_ ?_ ?_
    all_goals rintro ⟨j,k⟩ h; simp [R,S] at h ⊢ <;> omega
  simpa only [R,S,sum_filter,sum_product] using a

def diagonal (n w h : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :=
  ∑ t ∈ range (n+w+1), ∑ l ∈ range (h+1), (h.choose l:ℚ) *
    ∑ q ∈ range (w+1), if q ≤ t ∧ t-q ≤ n then
      (n.choose (t-q):ℚ) * (w.choose q:ℚ) * f (t-q) q l else 0

theorem diagonalEq (n w h : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    grouped n w h f = diagonal n w h f := by
  unfold grouped diagonal
  simp_rw [mul_sum]
  rw [triangle]
  apply sum_congr rfl
  intro t _
  rw [sum_comm (s:=range (h+1))]
  apply sum_congr rfl
  intro q _
  split
  · apply sum_congr rfl; intros; ring
  · simp

#print axioms diagonalEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
