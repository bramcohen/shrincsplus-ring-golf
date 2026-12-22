import Uniform2754ChainRepairGapPoolCells
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
variable {j : ℕ}
theorem forecastNN (s : Tier) (h : ℕ) : 0 ≤ forecast n k j s h := by
  have d : 1 ≤ degreeScale k.val (j+1) := le_max_left ..
  refine mul_nonneg (mul_nonneg (by norm_num) (coeffNN _ _ ?_ _)) (by positivity)
  intro t
  unfold Envelope.rates
  split_ifs <;> norm_num

theorem forecastEnd (s : Tier) (h : ℕ) (gt : n < h) :
    forecast n k j s h=0 := by rw [forecast,coeffEnd _ _ gt,mul_zero,zero_mul]

structure Weights (m : ℕ) where
  tilt : Fin m → ℚ
  fee : Fin m → Tier → ℚ
  coef : Fin 63 → ℕ → ℚ
  tail : Fin 63 → Fin m → ℚ

namespace Weights
variable {m : ℕ} (P : Weights m)

def lane (n : ℕ) (k : Fin 3) (j : ℕ) (i : Fin 63) (s : Tier) :=
  (∑ d ∈ range (n+1),forecast n k j s d * P.coef i d) +
    ∑ t,P.fee t s * P.tail i t

def pooled (n : ℕ) (k : Fin 3) (j : ℕ) (s : Tier) :=
  (∑ d ∈ range (n+1),forecast n k j s d * ∑ i ∈ kept n j,P.coef i d) +
    ∑ t,P.fee t s * ∑ i ∈ kept n j,P.tail i t

theorem gather (n : ℕ) (k : Fin 3) (j : ℕ) (s : Tier) :
    (∑ i ∈ kept n j,P.lane n k j i s) = P.pooled n k j s := by
  unfold lane pooled
  rw [sum_add_distrib]
  congr 1 <;> simp_rw [mul_sum] <;> rw [sum_comm]

structure Sound (n : ℕ) (k : Fin 3) (j : ℕ) : Prop where
  pos : ∀ t s,0 ≤ P.fee t s
  valid : ∀ t s,Tier.ok n s → ∀ d ≤ n,forecast n k j s d ≤ P.fee t s * (P.tilt t)^d
  nn : ∀ i ∈ kept n j,∀ d ≤ n,0≤P.coef i d
  nt : ∀ i ∈ kept n j,∀ t,0≤P.tail i t

variable {P}
theorem laneNN (h : P.Sound n k j) {i : Fin 63} (hi : i∈kept n j) (s : Tier) :
    0 ≤ P.lane n k j i s :=
  add_nonneg (sum_nonneg fun d e => mul_nonneg (forecastNN _ _) (h.nn i hi d (Nat.lt_succ_iff.mp (mem_range.mp e))))
    (sum_nonneg fun t _ => mul_nonneg (h.pos t s) (h.nt i hi t))
#print axioms gather
end Weights
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
