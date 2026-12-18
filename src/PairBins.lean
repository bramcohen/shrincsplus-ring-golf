import PairGrouped
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def bin (k j : ℕ) : ℚ := if k = j then 1 else 0

theorem countLe (a b : Atom) : countBoth a b ≤ 1020 := by
  have h (a : Atom) (v : Guard) : active a v ≤ 1 := by
    unfold active event choose3
    split <;> simp
  calc
    _ ≤ ∑ _ : Guard, (1:ℕ) := sum_le_sum fun v _ => by
      simpa only [one_mul] using Nat.mul_le_mul (h a v) (h b v)
    _ = _ := by simp only [sum_const,card_univ,size,smul_eq_mul,mul_one]

theorem expandBins (f : ℕ → ℚ) (j : ℕ) (hj : j ≤ 1020) :
    (∑ k ∈ range 1021, bin k j * f k) = f j := by
  simp [bin,ite_mul,mem_range,show j < 1021 by omega]

theorem columnBins (f : ℕ → ℚ) (xs : List (ℕ × ℕ)) (h : ∀ p ∈ xs, p.2 ≤ 1020) :
    (∑ k ∈ range 1021, column (bin k) xs * f k) = column f xs := by
  induction xs with
  | nil => simp [column]
  | cons p ps ih =>
    have h0 := h p (by simp)
    have tail := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    have e (g : ℕ → ℚ) : column g (p::ps) = p.1 * g p.2 + column g ps := rfl
    simp_rw [e,add_mul,sum_add_distrib,tail,mul_assoc,←mul_sum,expandBins f p.2 h0]

def Bins : Prop := ∀ k < 1021, groupedTotal (bin k) =
  column (bin k) positive - column (bin k) negative

theorem histogram (h : Bins) : Histogram := by
  intro f
  have hp : ∀ p ∈ positive, p.2 ≤ 1020 := by decide +kernel
  have hn : ∀ p ∈ negative, p.2 ≤ 1020 := by decide +kernel
  rw [←columnBins f positive hp,←columnBins f negative hn,←sum_sub_distrib]
  symm
  calc
    _ = ∑ k ∈ range 1021, (∑ a : Atom, ∑ b : Atom,
          weight a * weight b * bin k (countBoth a b)) * f k := by
      apply sum_congr rfl
      intro k hk
      rw [←sub_mul,groupedSum,h k (mem_range.mp hk)]
    _ = _ := by
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      simp only [mul_assoc,←mul_sum,expandBins f _ (countLe a b)]

theorem certified (h : Bins) (n : ℕ) (hn : n ≤ 27) :
    law n id = exactMean n ∧ FullGuard.second n = secondNum n / (1020:ℚ)^(n+2) :=
  bothColumns (histogram h) n hn
#print axioms certified
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
