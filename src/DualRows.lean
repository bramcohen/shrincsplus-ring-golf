import SiblingAtoms
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

-- The charge channel loses the rank index. The credit channel retains it.
variable (q : ℕ) (seven : Bool) (w : Kernel) (f : ℕ → Curve)
structure Dual where
  gross : ℕ → Step → ℚ
  rebate : ℕ → Step → ℕ → ℚ
  mean : ℕ → ℚ
  saving : ℕ → Curve
  grossNN : ∀ t u, 0 ≤ gross t u
  rebateNN : ∀ t u d, 0 ≤ rebate t u d
  meanNN : ∀ k, 0 ≤ mean k
  savingNN : ∀ k j, 0 ≤ saving k j
variable (b : Dual)

def highBill : ℕ → ℕ → State → ℚ
  | 0,_,a => b.mean a.k
  | n+1,t,a => ∑ u ∈ choices q t a, b.gross t u * highBill n (t+1) (u.after q)

def lowBill : ℕ → ℕ → State → ℕ → ℚ
  | 0,_,a,j => b.saving a.k j
  | n+1,t,a,j => ∑ u ∈ choices q t a, ∑ d ∈ range 54,
      b.rebate t u d * lowBill n (t+1) (u.after q) (min 242 (j+d))

structure Dominates : Prop where
  terminal : ∀ k j, k≤q → j≤242 → f k j + b.saving k j ≤ b.mean k
  gross : ∀ t, t<14 → ∀ a u, u ∈ choices q t a →
    (∑ d ∈ range 54, stepFee q seven w t u d) ≤ b.gross t u
  rebate : ∀ t, t<14 → ∀ a u, u ∈ choices q t a → ∀ d, d<54 →
    b.rebate t u d ≤ stepFee q seven w t u d

theorem dualStep (cover : Dominates q seven w f b) (n t : ℕ) (a : State) (j : ℕ)
    (h : n+t=14) (hj : j≤242) (hk : a.k≤q) :
    0 ≤ highBill q b n t a ∧ 0 ≤ lowBill q b n t a j ∧
      dp q seven w f n t a j + lowBill q b n t a j ≤ highBill q b n t a := by
  induction n generalizing t a j with
  | zero => exact ⟨b.meanNN _,b.savingNN _ _,cover.terminal _ _ hk hj⟩
  | succ n ih =>
    rw [highBill,lowBill,dp]
    have ht : t<14 := by omega
    have next (u : Step) (hu : u ∈ choices q t a) (d : ℕ) :=
      ih (t+1) (u.after q) (min 242 (j+d)) (by omega) (min_le_left _ _) (by
        change u.output ≤ q
        obtain ⟨_,m,r⟩ := (mem_filter.mp hu).2
        omega)
    refine ⟨sum_nonneg fun u hu => mul_nonneg (b.grossNN _ _) (next u hu 0).1,
      sum_nonneg fun u hu => sum_nonneg fun d _ =>
        mul_nonneg (b.rebateNN _ _ _) (next u hu d).2.1,?_⟩
    rw [←sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (cover.gross t ht a u hu) (next u hu 0).1)
    rw [sum_mul,←sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (next u hu d).2.2 (feeNN _ _ _ _ _ _))
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (cover.rebate t ht a u hu d (mem_range.mp hd)) (next u hu d).2.1)

def dualPrice (upper lower : ℕ → ℚ) :=
  (∑ k ∈ range (q+1), upper k * highBill q b 14 0 (initialState k)) -
  (∑ k ∈ range (q+1), lower k * lowBill q b 14 0 (initialState k) 0)

theorem dualTotal (cover : Dominates q seven w f b) (upper lower : ℕ → ℚ)
    (hi : ∀ k ≤ q, startCount q k ≤ upper k)
    (lo : ∀ k ≤ q, lower k ≤ startCount q k) :
    total q seven w f ≤ dualPrice q b upper lower := by
  rw [dualPrice,le_sub_iff_add_le,total,←sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  obtain ⟨a,c,m⟩ := dualStep q seven w f b cover 14 0 (initialState k) 0 rfl (by decide) h
  apply le_trans _ (mul_le_mul_of_nonneg_right (hi k h) a)
  apply le_trans _ (mul_le_mul_of_nonneg_left m (by unfold startCount binMass; positivity))
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (lo k h) c)

#print axioms dualStep
#print axioms dualTotal
end
end Short2755.Primary.Trio.Track.Block
