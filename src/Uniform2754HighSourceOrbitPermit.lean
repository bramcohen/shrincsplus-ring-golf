import Uniform2754HighSourceOrbitSynthetic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
variable {n m : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)

def siteEligible (v : Slot) := 8≤v.t ∧ v.t≤44 ∧ target k y v
structure Permit (n m : ℕ) where
  plan : Schedule n m
  valid : ∀ T : Finset (Fin n),T.card=m → ∀ l,∀ j ∈ T,siteEligible k y (plan T l j)

theorem permitBound (early : i<8) (x : Fin n → Key i) (c : ℕ) (v : Permit k y n m) :
    sectionCost k i y x (routeCost k y c m v.plan) ≤
    sectionCost k i y x (weightedCount (survivor k y) (charge k i y (units k y)) c m) := by
  apply scheduleBound
  intro T h l j u
  obtain ⟨lo,hi,good⟩ := v.valid T h l j u
  exact targetSupport k i y (x j) _ early lo hi good

def quote (n c m : ℕ) := mixedAmount k i y (survivor k y) (charge k i y (units k y)) n c m
def bookedCount (c m : ℕ) (b : Bucket n) :=
    mixedCount i (survivor k y) (charge k i y (units k y)) c m b
structure Stages (n m : ℕ) where
  same : Permit k y n m
  absent : Permit k y n m
  used : Fin m → Permit k y n (m-1)

def stageCost (c : ℕ) (v : Stages k y n m) (b : Bucket n) :=
    (Masks.ind (0<c)*chance (i+1))*routeCost k y (c-1) m v.same.plan b +
    ((1-chance (i+1))*routeCost k y c m v.absent.plan b +
    ((1-chance (i+1))*(2/2048))*∑ j,routeCost k y c (m-1) (v.used j).plan b)

theorem otherNN (t : ℕ) : 0 ≤ 1-chance t := by
  rw [sub_nonneg,chance,div_le_iff₀ (by positivity),one_mul]
  exact one_le_pow₀ (by norm_num)

theorem stageBound (early : i<8) (x : Fin n → Key i) (c : ℕ) (v : Stages k y n m) :
    sectionCost k i y x (stageCost k i y c v) ≤
    sectionCost k i y x (bookedCount k i y c m) := by
  have a := permitBound k i y early x (c-1) v.same
  have b := permitBound k i y early x c v.absent
  have d := sum_le_sum (s:=univ) (fun j _ => permitBound k i y early x c (v.used j))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  have e : 0≤Masks.ind (0<c)*chance (i+1) := by
    unfold Masks.ind chance
    split <;> positivity
  have r := otherNN (i+1)
  have p := add_le_add (mul_le_mul_of_nonneg_left a e)
    (add_le_add (mul_le_mul_of_nonneg_left b r)
      (mul_le_mul_of_nonneg_left d (mul_nonneg r (by norm_num : (0:ℚ)≤2/2048))))
  unfold sectionCost at *
  unfold stageCost bookedCount mixedCount merged
  simp only [sum_add_distrib,←mul_sum]
  rw [sum_comm (s:=group k i y x)]
  exact p.trans (le_of_eq (by ring))
#print axioms stageBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
