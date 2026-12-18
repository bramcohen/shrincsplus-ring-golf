import SiblingAtoms
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000

theorem totalOrder (q : ℕ) (seven : Bool) (w v : Kernel) (f g : ℕ → Curve)
    (nn : ∀ i j, 0 ≤ f i j) (last : ∀ i j, f i j ≤ g i j)
    (bound : ∀ t : Fin 14, ∀ k r n, ∀ d : Fin 54, w.edge t k r n d ≤ v.edge t k r n d) :
    total q seven w f ≤ total q seven v g := by
  have step (n t : ℕ) (a : State) (j : ℕ) (h : n+t=14) :
      0 ≤ dp q seven w f n t a j ∧ dp q seven w f n t a j ≤ dp q seven v g n t a j := by
    induction n generalizing t a j with
    | zero => exact ⟨nn _ _,last _ _⟩
    | succ n ih =>
      rw [dp,dp]
      constructor
      · exact sum_nonneg fun u _ => sum_nonneg fun d _ =>
          mul_nonneg (feeNN _ _ _ _ _ _) (ih (t+1) _ _ (by omega)).1
      · refine sum_le_sum fun u _ => sum_le_sum fun d hd => ?_
        have prev := ih (t+1) (u.after q) (min 242 (j+d)) (by omega)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (bound ⟨t,by omega⟩ _ _ _ ⟨d,mem_range.mp hd⟩)
            (capNN _ _ _ _)) prev.2 prev.1 (feeNN _ _ _ _ _ _)
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (step 14 0 (initialState k) 0 rfl).2 (by unfold startCount binMass; positivity)

#print axioms totalOrder
end
end Short2755.Primary.Trio.Track.Block
