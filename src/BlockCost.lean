import Trigger
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit

def stage (n : ℕ) : ℕ := if n<4 then 0 else if n<7 then 1 else if n<11 then 2 else (n-2)/3

theorem containsStage (n : ℕ) (h : n<44) :
    stage n < 14 ∧ offset (stage n) ≤ n ∧ n < offset (stage n+1) := by
  have tab : ∀ k < 44, stage k < 14 ∧ start (stage k) ≤ k ∧ k < start (stage k+1) :=
    by decide +kernel
  have t := tab n h
  rw [(schedule _ t.1).1,(schedule _ t.1).2.1]
  exact t

theorem priorStage (v x : Path) (n m : ℕ) (lt : n < m) (hm : m<44)
    (c : touch (edge v n) (edge x n)) (endHit : fires v x m) :
    3 ≤ stage m - stage n := by
  have a := containsStage n (lt.trans hm)
  have b := containsStage m hm
  have f : stage n < stage m := by
    by_contra! le
    have u : offset (stage m + 1) ≤ offset (stage n+1) :=
      sum_le_sum_of_subset (range_mono (by omega : stage m+1 ≤ stage n+1))
    exact noSecond v x _ _ _ a.1 a.2.1 (b.2.2.trans_le u) lt c endHit
  by_contra! h
  have k : n+1+(m-n-1)=m := by omega
  have u := earlyAges v x _ _ n (m-n-1) f b.1 a.2 (by rw [k]; exact b.2) (by omega) c
  rw [k] at u
  exact u endHit

theorem boostNN (v x : Path) (n : ℕ) : 1 ≤ boost v x n := by unfold boost; split <;> norm_num

theorem reactivate (v x : Path) (n j : ℕ) (h : n+1+j<44)
    (c : touch (edge v n) (edge x n))
    (gap : ∀ i, n < i → i<n+1+j → ¬touch (edge v i) (edge x i))
    (endHit : fires v x (n+1+j)) :
    (Mark.mk j (edge v (n+1+j)).1 (edge v (n+1+j)).2).rate ≤
      boost v x n * (ordinaryPrice (stage n) (stage (n+1+j))/1024) := by
  have a := containsStage n (by omega)
  have b := containsStage _ h
  have p := priorStage v x n _ (by omega) h c endHit
  apply (boostedRate v x n j h c gap endHit).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (boostNN v x n))
  rw [ordinaryPrice,if_neg (show ¬stage (n+1+j)-stage n≤2 by omega)]
  by_cases k : stage (n+1+j)-stage n≤4
  · rw [if_pos k]; split <;> norm_num
  · rw [if_neg k]
    have t := (ages _ _ n j (by omega : stage n < stage (n+1+j)) b.1 a.2 b.2).2.1 (by omega)
    rw [if_pos t]
    have u := minimum (stage (n+1+j)) (by omega)
    linarith only [u]

theorem equalParent (v x : Path) (n : ℕ) (h : n+1≤44) :
    (edge v (n+1)).1 = (edge x (n+1)).1 ↔ child (edge v n) = child (edge x n) := by
  rw [edgeChild _ _ h,edgeChild _ _ h,Fin.ext_iff,edge,edge]

theorem sharedLast (v x : Path) (n j : ℕ) (h : n+1+j<44)
    (gap : ∀ i, n < i → i<n+1+j → ¬touch (edge v i) (edge x i))
    (same : (edge v (n+1+j)).1 = (edge x (n+1+j)).1) : j=0 := by
  by_contra k
  rw [show n+1+j=n+j+1 by omega,equalParent _ _ _ (by omega)] at same
  exact gap (n+j) (by omega) (by omega) (.inr (.inl same))

#print axioms reactivate
#print axioms sharedLast
end
end Short2755.Primary.Trio.Track
