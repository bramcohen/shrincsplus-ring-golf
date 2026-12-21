import Uniform2754OrderedPinSum
import Uniform2754OrderedDateTwelve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews.Pins
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

open Partial _root_.Uniform2754.OrderedAssign

def row (n k : ℕ) :=
  (1/2048:ℚ)^k * ∑ h ∈ range (n-k+1), choose8 (1/2048) (n-k) h * table8 k h

theorem row_eq (n k : ℕ) (hk : k ≤ n) :
    n.choose k * row n k = ∑ h ∈ range (n+1-k), dateTwelveTerm table8 n k h := by
  rw [row,show n+1-k=n-k+1 by omega,mul_sum,mul_sum]
  apply sum_congr rfl
  intro h hh
  clear hh
  have e : n.descFactorial (k+h) = n.descFactorial k * (n-k).descFactorial h := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [← Nat.add_assoc,Nat.descFactorial_succ,ih,Nat.descFactorial_succ,Nat.sub_sub]
      ring
  have ek : (k.factorial:ℚ) ≠ 0 := by positivity
  have eh : (h.factorial:ℚ) ≠ 0 := by positivity
  simp only [dateTwelveTerm,tariffT,e,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,choose8,pow_add,div_pow]
  field_simp
  ring

variable {n : ℕ} (s : Finset (Fin n))

theorem quote_eq :
    endQuote (fun j => state (j ∈ s)) =
    ∑ h ∈ range (n-s.card+1), choose8 (1/2048) (n-s.card) h * table8 s.card h := by
  let g := fun j => state (j ∈ s)
  have a : count8 g 0 = s.card := by
    unfold count8
    congr 1
    ext j
    by_cases h : j ∈ s <;> simp [g,state,h,group8]
  have c : count8 g 2 = 0 := by
    apply card_eq_zero.mpr
    ext j
    by_cases h : j ∈ s <;> simp [g,state,h,group8]
  have b : count8 g 1 = n-s.card := by
    have t := countSum8 g
    rw [a,c,Fintype.card_fin] at t
    omega
  rw [tableEq8,reweight8,a,b,c]
  simp [choose8]

theorem quote_nonneg : 0 ≤ endQuote (fun j => state (j ∈ s)) := by
  unfold endQuote avg
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun _ _ => sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (tagNN _ k)

theorem subset_bound :
    (∏ j : Fin n, mass (j ∈ s)) * endQuote (fun j => state (j ∈ s)) ≤
    (15 * 2^44 : ℚ)^n * row n s.card := by
  rw [row,←quote_eq,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (quote_nonneg s)
  calc
    _ ≤ ∏ j : Fin n, (15 * 2^44 : ℚ) * (if j ∈ s then 1/2048 else 1) := by
      apply prod_le_prod
      · intro j _
        by_cases h : j ∈ s <;> norm_num [mass,h,laps]
      intro j _
      by_cases h : j ∈ s <;> norm_num [mass,h,laps]
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←prod_filter]
      simp

theorem bound_le (n : ℕ) : bound n ≤ (15 * 2^44 : ℚ)^n * dateTwelveSum table8 n := by
  refine (sum_le_sum (fun s _ => subset_bound s) (s:=univ)).trans_eq ?_
  rw [←mul_sum,←powerset_univ,sum_powerset_apply_card,card_univ,Fintype.card_fin,dateTwelveSum_eq]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [nsmul_eq_mul,row_eq n k (by simpa using hk)]

#print axioms bound_le
