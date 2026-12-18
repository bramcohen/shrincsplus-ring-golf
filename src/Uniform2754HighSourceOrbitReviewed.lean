import Uniform2754HighSourceOrbitTrade
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitReviewed
open Finset Contacts Batch OrbitSpare
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
def uplift (i q : ℕ) := match i,q with
  | 0,29 => 4
  | 0,30 => 4
  | 0,31 => 4
  | 0,32 => 4
  | 0,33 => 4
  | 0,34 => 4
  | 0,35 => 4
  | 0,36 => 4
  | 0,37 => 4
  | 0,38 => 4
  | 0,39 => 4
  | 0,40 => 4
  | 0,41 => 4
  | 0,42 => 4
  | 0,43 => 4
  | 0,44 => 4
  | 0,45 => 4
  | 0,46 => 4
  | 0,52 => 4
  | 1,29 => 4
  | 1,30 => 4
  | 1,31 => 4
  | 1,32 => 4
  | 1,33 => 4
  | 1,34 => 4
  | 1,35 => 4
  | 1,36 => 4
  | 1,37 => 4
  | 1,38 => 4
  | 1,39 => 4
  | 1,40 => 4
  | 1,41 => 4
  | 1,42 => 4
  | 1,43 => 4
  | 1,44 => 4
  | 1,45 => 4
  | 1,46 => 4
  | 1,52 => 4
  | 2,29 => 632
  | 2,30 => 539
  | 2,31 => 475
  | 2,32 => 400
  | 2,33 => 307
  | 2,34 => 220
  | 2,35 => 159
  | 2,36 => 117
  | 2,37 => 96
  | 2,38 => 81
  | 2,39 => 147
  | 2,40 => 118
  | 2,41 => 339
  | 2,42 => 320
  | 2,43 => 2487
  | 2,44 => 7032
  | 2,45 => 5009
  | 2,46 => 5545
  | 2,52 => 3947
  | _,_ => 0
def increase (wide : Bool) (i q : ℕ) := OrbitTrade.increase wide i q + uplift i q
def total (wide small old : Bool) :=
  ∑ k : Fin 3,∑ e ∈ range 98,(optionRow small old k.val (e+1)+increase wide k.val (e+1))
theorem reviewed : (total true false false:ℚ)/2^20 + OrbitPrices.reserve ≤ 1093 := by
  rw [show total true false false = 1145335201 by decide +kernel]
  norm_num [OrbitPrices.reserve,correction]
theorem reviewedExtra : (total true true true:ℚ)/2^20 + OrbitPrices.reserve ≤ 1014 := by
  rw [show total true true true = 1063112892 by decide +kernel]
  norm_num [OrbitPrices.reserve,correction]
theorem priced (wide small old : Bool) (ceiling : ℚ)
    (fits : (total wide small old:ℚ)/2^20 + OrbitPrices.reserve ≤ ceiling)
    (extra : Fin 3 → ℕ → ℚ) (early : ∀ k i, i < 98 → EarlyQuote k (i+1) (extra k i))
    (complete : ∀ k i (h : i < 98), (early k i h).complete ≤
      ((OrbitPrices.reduced k.val (i+1) - (if small then earlyCredit k.val (i+1) else 0) + increase wide k.val (i+1) : ℕ):ℚ) / 2^20)
    (late : ∀ k e, e < 98 → grouped k e ≤
      (((allocation k.val (e+1)).late - (if old then lateCredit k.val (e+1) else 0) : ℕ):ℚ) / 2^20)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, extra k i) ≤ OrbitPrices.reserve) :
    largeBill (during deepRate) ≤ ceiling/10^6 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<10^6),mul_comm,billIdentity]
  refine le_trans ?_ fits
  refine le_trans ?_ (add_le_add_right corr ((total wide small old:ℚ)/2^20))
  unfold total
  push_cast
  simp only [sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro i hi
  have l := late k i (mem_range.mp hi)
  let e := early k i (mem_range.mp hi)
  have g := complete k i (mem_range.mp hi)
  unfold optionRow
  simp only [Nat.cast_add]
  simp only [Nat.cast_add] at g
  linarith only [e.cover,g,e.gapOK,e.skipOK,l]
#print axioms priced
#print axioms reviewed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitReviewed
