import Uniform2754HighSourceOrbitSpare
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitTrade
open Finset Contacts Batch OrbitSpare
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
def relaxed (i q : ℕ) :=
  match i,q with
  | 0,29 => 164414
  | 0,30 => 118863
  | 0,31 => 89026
  | 0,32 => 63539
  | 0,33 => 40538
  | 0,34 => 23967
  | 1,29 => 220194
  | 1,30 => 175257
  | 1,31 => 146014
  | 1,32 => 116357
  | 1,33 => 81040
  | 1,34 => 51945
  | 1,46 => 788207
  | 2,29 => 3616
  | 2,30 => 2899
  | 2,31 => 2451
  | 2,32 => 1988
  | 2,33 => 1389
  | 2,34 => 891
  | 2,46 => 34019
  | _,_ => 0
def direct (i q : ℕ) :=
  match i,q with
  | 0,29 => 1104586
  | 0,30 => 812890
  | 0,31 => 617902
  | 0,32 => 447158
  | 0,33 => 296464
  | 0,34 => 184709
  | 0,35 => 101846
  | 0,36 => 67574
  | 0,37 => 50948
  | 0,38 => 40827
  | 0,39 => 78872
  | 0,40 => 57606
  | 0,41 => 164697
  | 0,42 => 160124
  | 0,43 => 1918890
  | 0,44 => 7698161
  | 0,45 => 1080856
  | 0,46 => 1043506
  | 0,52 => 336355
  | 1,29 => 1041865
  | 1,30 => 845483
  | 1,31 => 715570
  | 1,32 => 579072
  | 1,33 => 420273
  | 1,34 => 285348
  | 1,35 => 161318
  | 1,36 => 115524
  | 1,37 => 93852
  | 1,38 => 80641
  | 1,39 => 166900
  | 1,40 => 132670
  | 1,41 => 421313
  | 1,42 => 412272
  | 1,43 => 4195556
  | 1,44 => 14752291
  | 1,45 => 5878032
  | 1,46 => 7119037
  | 1,52 => 3772690
  | 2,29 => 14865
  | 2,30 => 12177
  | 2,31 => 10482
  | 2,32 => 8656
  | 2,33 => 6311
  | 2,34 => 4296
  | 2,35 => 2361
  | 2,36 => 1686
  | 2,37 => 1366
  | 2,38 => 1165
  | 2,39 => 2393
  | 2,40 => 1908
  | 2,41 => 6177
  | 2,42 => 5891
  | 2,43 => 54324
  | 2,44 => 163427
  | 2,45 => 110204
  | 2,46 => 154731
  | 2,52 => 79312
  | _,_ => 0

def increase (wide : Bool) (i q : ℕ) := if wide then direct i q else relaxed i q
def total (wide small old : Bool) :=
  ∑ k : Fin 3,∑ e ∈ range 98,(optionRow small old k.val (e+1)+increase wide k.val (e+1))
theorem averaged : (total false false false:ℚ)/2^20 + OrbitPrices.reserve ≤ 1039 := by
  rw [show total false false false = 1089338283 by decide +kernel]
  norm_num [OrbitPrices.reserve,correction]
theorem averagedExtra : (total false true true:ℚ)/2^20 + OrbitPrices.reserve ≤ 961 := by
  rw [show total false true true = 1007115974 by decide +kernel]
  norm_num [OrbitPrices.reserve,correction]
theorem bothDirections : (total true false false:ℚ)/2^20 + OrbitPrices.reserve ≤ 1093 := by
  rw [show total true false false = 1145307079 by decide +kernel]
  norm_num [OrbitPrices.reserve,correction]
theorem bothDirectionsExtra : (total true true true:ℚ)/2^20 + OrbitPrices.reserve ≤ 1014 := by
  rw [show total true true true = 1063084770 by decide +kernel]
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
#print axioms bothDirections
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitTrade
