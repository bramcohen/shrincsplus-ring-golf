import Uniform2754LatePrefixPlans
import Mathlib.Tactic.GCongr

/-! Sum both direction choices at both direct sites over a pool. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {n : ℕ} (r : Row) (t : ℕ) (s : State) (m mode : ℕ)
variable (d : Fin n → ℕ) (F : Move → ℚ)

private theorem flip_discount (b : Bool) :
    (if !b then (2:ℚ) else 1) = (if b then 1 else 2) := by
  cases b <;> rfl

private theorem sum_direct (P : Finset (Fin n)) (f g : Fin n → ℕ) (b : Bool)
    (u v w : ℚ) (x : ℕ) {y : ℕ} (lo : ∑ i ∈ P, f i ≤ x) (hi : ∑ i ∈ P, g i ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ∑ i ∈ P, ((unitRate (f i)+unitRate (g i))/2*u +
      unitRate (g i)/2*(if b then 1 else 2)*v + unitRate (f i)/2*w) ≤
    (unitRate x+unitRate y)/2*u + unitRate y/2*(if b then 1 else 2)*v + unitRate x/2*w := by
  simp only [div_eq_mul_inv,sum_add_distrib,←sum_mul,sum_units]
  have pos : 0 ≤ (if b then (1:ℚ) else 2) := by split <;> positivity
  unfold unitRate
  gcongr

private theorem quad (x y u v w : ℚ) (b : Bool) (cost : Plan n → ℚ) (a : Bool) (i : Fin n)
    (ha : cost (.direct a i true false) = x / 2 * 1 * u)
    (hc : cost (.direct a i true true) = y / 2 * 1 * u)
    (hd : cost (.direct a i false true) = y / 2 * (if !b then 2 else 1) * v)
    (he : cost (.direct a i false false) = x / 2 * 1 * w) :
    ((directs a i).map cost).sum = (x+y)/2*u + y/2*(if b then 1 else 2)*v + x/2*w := by
  simp only [directs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ha,hc,hd,he,
    flip_discount,mul_one,add_zero,add_div,add_mul,add_assoc]

theorem direct_pool (P : Finset (Fin n)) (a : Bool) (nn : ∀ v, 0 ≤ F v)
    (near far : ℕ) (lo : ∑ i ∈ P, lanePoint r d t 2049 i ≤ near)
    (hi : ∑ i ∈ P, lanePoint r d t 1024 i ≤ far) :
    ((P.toList.flatMap (directs a)).map (Plan.cost r t s m mode d F)).sum ≤
      directSum s (m+(mode == 2).toNat) near far (rebate r t s && !s.pending) a F := by
  let next := m+(mode == 2).toNat
  let discount := rebate r t s && !s.pending
  have eq (i : Fin n) :
      ((directs a i).map (Plan.cost r t s m mode d F)).sum =
        directSum s next (lanePoint r d t 2049 i) (lanePoint r d t 1024 i) discount a F := by
    unfold directSum
    exact quad (unitRate (lanePoint r d t 2049 i)) (unitRate (lanePoint r d t 1024 i))
      (F (visitMove s next a)) (F (leaveMove next a)) (F (joinMove s next a)) discount
      (Plan.cost r t s m mode d F) a i rfl rfl rfl rfl
  rw [sum_bind,sum_plan]
  simp_rw [eq]
  simp only [directSum,next,discount]
  exact sum_direct P (lanePoint r d t 2049) (lanePoint r d t 1024) discount
    (F (visitMove s next a)) (F (leaveMove next a)) (F (joinMove s next a)) near lo hi
    (nn _) (nn _) (nn _)

#print axioms direct_pool
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
