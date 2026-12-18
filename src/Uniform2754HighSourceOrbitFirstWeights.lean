import Uniform2754HighSourceOrbitFirstAdjoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
def extra (t c j : ℕ) := excess t c j-1

theorem extraNN (t c j : ℕ) : 0 ≤ extra t c j :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num))

theorem extraPaid (t c j : ℕ) :
    extra t c j * 2^(c-(t+11)) ≤ (2:ℚ)^j - 1 := by
  unfold extra excess
  by_cases l : j≤c-(t+11)
  · rw [Nat.sub_eq_zero_of_le l,pow_zero,sub_self,zero_mul]
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  rw [sub_mul,←pow_add,Nat.sub_add_cancel (le_of_not_ge l),one_mul]
  exact sub_le_sub_left (one_le_pow₀ (by norm_num)) _

theorem weighted {t c j r : ℕ} {L V : ℚ}
    (lp : 0 ≤ L) (vp : 0 ≤ V)
    (age : (2:ℚ)^((c-(t+11))*(r-1))*L^r ≥ 1)
    (gain : ((2:ℚ)^j-1)^(r-1) ≤ V^r) :
    (extra t c j)^(r-1) ≤ (L*V)^r := by
  have e := pow_le_pow_left₀ (mul_nonneg (extraNN t c j) (by positivity)) (extraPaid t c j) (r-1)
  rw [mul_pow,←pow_mul] at e
  have d := mul_le_mul_of_nonneg_right (e.trans gain) (pow_nonneg lp r)
  rw [mul_assoc,mul_comm (V^r),←mul_pow] at d
  exact (le_mul_of_one_le_right (pow_nonneg (extraNN _ _ _) _) age).trans d

theorem paidSet {S : Finset (Fin n)} {t : ℕ} {c j : Fin n → ℕ}
    (L V : ℕ → Fin n → ℚ) (lp : ∀ r i,0 ≤ L r i) (vp : ∀ r i,0 ≤ V r i)
    (age : ∀ U∈pairs S, ∀ i∈U,
      (2:ℚ)^((c i-(t+11))*(U.card-1))*(L U.card i)^U.card ≥ 1)
    (gain : ∀ U∈pairs S, ∀ i∈U,((2:ℚ)^j i-1)^(U.card-1) ≤ (V U.card i)^U.card)
    {a : Fin n} (ha : a∈S) (mx : ∀ i∈S,extra t (c i) (j i) ≤ extra t (c a) (j a)) :
    (∏ i∈S.erase a,excess t (c i) (j i)) ≤
      1 + ∑ U∈pairs S,(∏ i∈U,L U.card i) * ∏ i∈U,V U.card i := by
  have e (i : Fin n) : excess t (c i) (j i) = 1+extra t (c i) (j i) := by unfold extra; ring
  simp_rw [e]
  refine noSingle (fun i => extraNN t (c i) (j i)) ha mx _
    (fun _ _ => mul_nonneg (prod_nonneg fun i _ => lp _ i) (prod_nonneg fun i _ => vp _ i)) ?_
  intro U u
  rw [←prod_mul_distrib,←prod_pow,←prod_pow]
  exact prod_le_prod (fun i _ => pow_nonneg (extraNN _ _ _) _)
    (fun i m => weighted (lp _ _) (vp _ _) (age U u i m) (gain U u i m))

#print axioms paidSet
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
