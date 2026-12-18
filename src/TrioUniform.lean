import TrioSupport
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)
open Shared RootIndividual
private theorem avgDiff {A : Type} [Fintype A] (f g : A → ℚ) :
    umean A (fun a => f a - g a) = umean A f - umean A g := by
  unfold umean
  rw [sum_sub_distrib,sub_div]
theorem varGuard {n : ℕ} (hn : n ≤ 27) : exactMean n ^ 2 ≤ secondLaw n := by
  have a := Cert.actual n hn
  change umean (Fin n → Guard) (fun z => ratio z) = exactMean n at a
  have h := umean_nonneg (A:=Fin n → Guard) (fun z => sq_nonneg (ratio z - exactMean n))
  simp only [sub_sq,umean_add,avgDiff,umean_mul_right,umean_mul_left,umean_const,a] at h
  change exactMean n ^ 2 ≤ umean (Fin n → Guard) (fun z => ratio z ^ 2)
  nlinarith only [h]
variable (i : Fin 31) (B : Helpers i) (R : Matrix (load i)) (p q : Phys)
theorem keptNN : 0 ≤ retained lawTrim i B R p :=
  (Trio.feasible (Trio.meanNN _) (lawNN _) (Trio.directNN _ _ _ _)).1
theorem keptCap : retained lawTrim i B R p * m i B (dest i p) ≤ 2*d .equal := by
  let n := Trio.number i B R p
  have e : m i B (dest i p) = exactMean n := congrArg exactMean (Rank.stable i B R (dest i p)).symm
  rw [e]
  have hd := (repricing .equal).1
  rcases (Trio.meanNN n).eq_or_lt with hn|hn
  · rw [←hn,mul_zero]; positivity
  apply (mul_le_mul_iff_left₀ hn).mp
  rw [mul_assoc,←pow_two]
  exact (mul_le_mul_of_nonneg_left (varGuard (Cert.countBound i (affix B R) (dest i p)))
    (keptNN i B R p)).trans (capChosen (Trio.meanNN n) (Trio.directNN i B R p))
theorem exactTermCap : exactTerm lawTrim i B R p q ≤ d .equal := by
  have hd := (repricing .equal).1
  unfold exactTerm
  apply (div_le_iff₀ (by positivity : 0 < 4*d .equal)).mpr
  rw [show d .equal * (4*d .equal) = (2*d .equal)*(2*d .equal) by ring]
  unfold GG
  by_cases h : dest i p = dest i q
  · rw [if_pos h]
    have e : law (occupancy i B (dest i p)) (fun x => x*x) = secondLaw (Trio.number i B R q) := by
      rw [secondLaw,Trio.number,Rank.stable,←h]
      simp only [pow_two]
    rw [e,mul_assoc]
    have upper : retained lawTrim i B R q * secondLaw (Trio.number i B R q) ≤
        2*d .equal*m i B (dest i p) := by
      have f : m i B (dest i p) = exactMean (Trio.number i B R q) := by rw [h,m,Trio.number,Rank.stable]
      rw [f]
      exact capChosen (Trio.meanNN _) (Trio.directNN _ _ _ _)
    apply (mul_le_mul_of_nonneg_left upper (keptNN i B R p)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (keptCap i B R p) (by positivity)
  rw [if_neg h,mom,mom,mul_mul_mul_comm]
  exact mul_le_mul (keptCap i B R p) (keptCap i B R q)
    (mul_nonneg (keptNN i B R q) (Trio.meanNN _)) (by positivity)
def countMax (i : Fin 31) := (((2*load i)^4*16:ℕ):ℚ)^2 * d .equal
theorem earlierCap (hi : layer i = 0) : fullEarlier lawTrim i B R ≤ countMax i := by
  have hd := (repricing .equal).1
  let c (x : Phys) : ℚ := if x ∈ supported i B R then 1 else 0
  have zero (x : Phys) (hx : x ∉ supported i B R) : retained lawTrim i B R x = 0 := by
    have h : Trio.direct i B R x = 0 := by by_contra n; exact hx (mem_filter.mpr ⟨mem_univ _,n⟩)
    rw [retained,h,lawTrim,Trio.chosen,mul_zero]
  have upper (x y : Phys) :
      (if frontKey 2 x = frontKey 2 y then 0 else exactTerm lawTrim i B R x y) ≤ c x*c y*d .equal := by
    by_cases a : x ∈ supported i B R
    · by_cases b : y ∈ supported i B R
      · simp only [c,if_pos a,if_pos b,one_mul]
        split
        · exact hd.le
        · exact exactTermCap i B R x y
      · simp [c,b,exactTerm,zero y b]
    · simp [c,a,exactTerm,zero x a]
  apply (sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) (fun y _ => upper x y))).trans
  simp only [←sum_mul,←mul_sum,c,sum_boole,filter_mem_eq_inter,univ_inter,←pow_two,countMax]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (supportCount i B R hi)) 2) hd.le
#print axioms earlierCap
end
end Short2755.Primary.TrioCross
