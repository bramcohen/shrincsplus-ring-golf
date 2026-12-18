import BlockKernel
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
variable (q : ℕ) (seven : Bool) (w : Kernel) (last : ℕ → Curve)

theorem selected (S : Finset Lane) (t : ℕ) (a : State) (h : Cohesive q S t a)
    (ht : t<14) (l : Lane) (hl : l ∈ S) : lookup l t ∈ choices q t a := by
  have k : (lookup l t).allowed q t := by
    rw [here _ _ ht]
    exact (h.1 l hl).2.1 ⟨t,ht⟩
  exact (h.2.1 l hl ht) ▸ isChoice q t _ k

theorem sumEval (nn : ∀ i j, 0 ≤ last i j)
    (n t : ℕ) (len : n+t=14) (S : Finset Lane) (a : State) (j : ℕ)
    (h : Cohesive q S t a) :
    (∑ l ∈ S, eval q seven w last l n t a j) ≤ dp q seven w last n t a j := by
  induction n generalizing t S a j with
  | zero =>
    have c : S.card ≤ 1 := card_le_one.mpr fun l b r e =>
      funext fun i => h.2.2 l b r e i (by omega)
    simp only [eval,dp,sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (nn _ _) (by exact_mod_cast c)
  | succ n ih =>
    rw [dp,←sum_fiberwise_of_maps_to (selected q S t a h (by omega))]
    apply sum_le_sum
    intro u _
    have e (l : Lane) (p : l ∈ restrictTo S t u) :
        eval q seven w last l (n+1) t a j =
          ∑ d ∈ range 54, stepFee q seven w t u d *
            eval q seven w last l n (t+1) (u.after q) (min 242 (j+d)) := by
      rw [eval,(mem_filter.mp p).2]
    change (∑ l ∈ restrictTo S t u, eval q seven w last l (n+1) t a j) ≤ _
    rw [sum_congr (rfl : restrictTo S t u = _) e,sum_comm]
    apply sum_le_sum
    intro d _
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (ih _ (by omega) _ _ _ (continueWith q S t a h u))
      (feeNN _ _ _ _ _ _)

def entry (l : Lane) := (l 0).input.k
def charge (l : Lane) := startCount q (entry l) *
  eval q seven w last l 14 0 (initialState (entry l)) 0

def total := ∑ k ∈ range (q+1), startCount q k * dp q seven w last 14 0 (initialState k) 0

theorem evaluate (nn : ∀ i j, 0 ≤ last i j)
    (S : Finset Lane) (ok : ∀ l ∈ S, legal q l) :
    (∑ l ∈ S, charge q seven w last l) ≤ total q seven w last := by
  have valid (l : Lane) (h : l ∈ S) : entry l ∈ range (q+1) := by
    have a := ((ok l h).2.1 0).1
    unfold State.total at a
    rw [entry,mem_range]; omega
  rw [total,←sum_fiberwise_of_maps_to valid]
  apply sum_le_sum
  intro k _
  let T := S.filter fun l => entry l=k
  have c : Cohesive q T 0 (initialState k) := by
    refine ⟨fun l p => ok l (mem_filter.mp p).1,?_,fun _ _ _ _ _ h => (by omega)⟩
    intro l p _
    obtain ⟨u,a⟩ := mem_filter.mp p
    rw [←a]
    exact (ok l u).1
  have e (l : Lane) (p : l ∈ T) : charge q seven w last l =
      startCount q k * eval q seven w last l 14 0 (initialState k) 0 := by
    rw [charge,(mem_filter.mp p).2]
  rw [sum_congr (rfl : T = _) e,←mul_sum]
  exact mul_le_mul_of_nonneg_left (sumEval q seven w last nn 14 0 rfl T _ 0 c)
    (by unfold startCount binMass;positivity)

theorem transfer (i : Fin 31) (x : Phys) (h : ordinaryTarget x seven)
    (nn : ∀ i j, 0 ≤ last i j)
    (price : ∀ l ∈ lanes i x, groupedBill i x last seven l ≤ charge (load i) seven w last l) :
    exactBill i x last ≤ total (load i) seven w last :=
  (paidRoutes i x last seven h).trans ((sum_le_sum price).trans
    (evaluate _ _ _ _ nn _ (validRoutes i x seven h)))
#print axioms evaluate
#print axioms transfer
end
end Short2755.Primary.Trio.Track.Block
