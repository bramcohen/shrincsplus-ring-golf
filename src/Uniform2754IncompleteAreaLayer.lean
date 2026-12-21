import Uniform2754IncompleteRateInterval
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem


def layerMass (n : ℕ) (start N : ℤ) :=
  (N+1).toNat * (2^n / 2049) + countHits (N+1) start (size n % 2049)

theorem massCount (n : ℕ) (start N : ℤ) (small : N+1 ≤ 2049) :
    (∑ x ∈ Icc 0 N, residueCount n (x-start)) = layerMass n start N := by
  have eq : Ico 0 (N+1) = Icc 0 N := by ext x; simp only [mem_Ico,mem_Icc]; omega
  rw [layerMass,←countHits_eq _ _ _ small (by omega),eq]
  simp only [residueCount,sum_add_distrib,sum_const,smul_eq_mul,Int.card_Icc,sub_zero]
  rw [←sum_filter]
  simp

theorem layerSum (y : ℤ) (u : Spot) (i : ℕ) (N : ℤ) (age : u.1 < 11)
    (small : N+1 ≤ 2049) :
    (∑ x ∈ Icc 0 N, exactFollow y u (i,x)) =
      (layerMass (11+i-u.1) (intervalStart y u i) N : ℚ) / 2^(11+i-u.1) := by
  simp only [intervalRate y u i _ age,←sum_div,←Nat.cast_sum,massCount _ _ _ small]

theorem weightedEnds (N : ℤ) (pos : 0 < N) (f : ℤ → ℚ) (edge inside : ℚ) :
    (∑ x ∈ Icc 0 N, f x * (if x = 0 ∨ x = N then edge else inside)) =
      (∑ x ∈ Icc 0 N, f x) * inside + (f 0 + f N) * (edge-inside) := by
  have point (x : ℤ) :
      f x * (if x = 0 ∨ x = N then edge else inside) =
        f x * inside + ((if x = 0 then f 0 else 0) + (if x = N then f N else 0)) *
          (edge-inside) := by
    by_cases x0 : x = 0
    · subst x
      simp [ne_of_lt pos]
      ring
    by_cases xN : x = N
    · subst x
      simp [x0]
      ring
    simp [x0,xN]
  simp only [point,sum_add_distrib,←sum_mul]
  simp [pos.le]

#print axioms layerSum
#print axioms weightedEnds
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
