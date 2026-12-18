import Uniform2754ChainActiveRole
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
attribute [local instance] kindFinite

theorem linSub (d : Fin 4) {f g : Profile → ℚ} (a : Lin d f) (b : Lin d g) :
    Lin d (fun x => f x-g x) := by
  unfold Lin at *
  rw [mul_sub,a,b]
  fin_cases d <;> simp [combine] <;> ring

theorem linAdd (d : Fin 4) {f g : Profile → ℚ} (a : Lin d f) (b : Lin d g) :
    Lin d (fun x => f x+g x) := by
  unfold Lin at *
  rw [mul_add,a,b]
  fin_cases d <;> simp [combine] <;> ring

variable {J : Type} [Fintype J] [DecidableEq J]
theorem linProd (d : Fin 4) (x : J) (F : J → Profile → ℚ) (h : Lin d (F x)) :
    Lin d (fun f => ∏ r, F r (if r=x then f else role 0)) := by
  have eq (f : Profile) : (∏ r, F r (if r=x then f else role 0)) =
      F x f * ∏ r ∈ univ.erase x, F r (role 0) := by
    rw [←mul_prod_erase _ _ (mem_univ x),if_pos rfl]
    congr 1
    exact prod_congr rfl fun r hr => by rw [if_neg (mem_erase.mp hr).1]
  simp_rw [eq]
  exact linMul d _ h

theorem linBasis (d : Fin 4) (u b : ℕ) (s : J → Kind) (x : J)
    (S : Finset ℕ) (a c j : ℕ) :
    Lin d (fun f => (basisGrid u b s x f S a c j:ℚ)) := by
  simp only [basisGrid,Int.cast_sum,Int.cast_ite,Int.cast_zero,Int.cast_mul,Int.cast_prod,Int.cast_natCast,Nat.cast_prod]
  apply linSum
  intro y _
  by_cases e : population y .one=a ∧ population y .two=c
  · simp only [if_pos e]
    apply linSum
    intro t _
    have p := linProd d x (fun r f => (entries u b (s r) f S (y r) t:ℚ))
      (linEntry u b (s x) S (y x) t d)
    have lm {f : Profile → ℚ} (a : ℚ) (e : Lin d f) :
        Lin d (fun z => a*f z) := by
      simp_rw [mul_comm a]
      exact linMul _ _ e
    exact lm _ p
  simp only [if_neg e]
  exact linZero d

def recover (size n : ℕ) (I : Integral) (a c : ℕ) : ℕ → ℚ
  | 0 => (∑ j ∈ range 12, (I ∅ a c j:ℚ)) - ∑ j ∈ range 12, (signed size n I a c j:ℚ)
  | j+1 => (signed size n I a c j:ℚ)

theorem linRecover (d : Fin 4) (size n : ℕ) (I : Profile → Integral)
    (h : ∀ S a c j, Lin d (fun f => (I f S a c j:ℚ))) (a c j : ℕ) :
    Lin d (fun f => recover size n (I f) a c j) := by
  have r (k : ℕ) : Lin d (fun f => (signed size n (I f) a c k:ℚ)) := by
    by_cases e : 0<n ∧ 0<size-a-c
    · simp only [signed,if_pos e,Int.cast_add,Int.cast_sub]
      exact linSub d (linAdd d (linAdd d (linAdd d
        (linSub d (linSub d (linSub d (h ..) (h ..)) (h ..)) (h ..))
        (h ..)) (h ..)) (h ..)) (h ..)
    simp only [signed,if_neg e,Int.cast_zero]
    exact linZero d
  cases j with
  | zero => exact linSub d (linSum d _ _ (fun k _ => h ∅ a c k)) (linSum d _ _ (fun k _ => r k))
  | succ j => exact r j

theorem checkedValue {size n : ℕ} {I : Integral} {M : Matrix} (ok : Checked size n I M)
    (a c : ℕ) (ac : a+c ≤ size) (j : ℕ) (hj : j < 13) :
    recover size n I a c j = (M a c j:ℚ) := by
  have z (k : ℕ) (hk : k ∈ range 12) : (signed size n I a c k:ℚ) = (M a c (k+1):ℚ) := by
    exact_mod_cast (ok a c ac).2 k (mem_range.mp hk)
  cases j with
  | succ j => exact z j (mem_range.mpr (by omega))
  | zero =>
    rw [recover,sum_congr rfl z,←Int.cast_sum,(ok a c ac).1]
    simp

#print axioms linBasis
#print axioms linRecover
end
end Uniform2754.ChainActive
