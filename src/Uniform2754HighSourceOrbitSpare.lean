import Uniform2754HighSourceOrbitPrices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitSpare
open Finset Contacts Batch OrbitPrices
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 22000
def earlyCredit (i q : ℕ) :=
  match i,q with
  | 0,29 => 1742266
  | 0,30 => 1309687
  | 0,31 => 954538
  | 0,32 => 672516
  | 0,33 => 460050
  | 0,34 => 319252
  | 0,35 => 287057
  | 0,36 => 224717
  | 0,37 => 204936
  | 0,38 => 202417
  | 0,39 => 496314
  | 0,40 => 399436
  | 0,41 => 1236847
  | 0,42 => 1358435
  | 0,43 => 4268059
  | 0,44 => 321472
  | 0,45 => 1204319
  | 1,29 => 787016
  | 1,30 => 651550
  | 1,31 => 527085
  | 1,32 => 410736
  | 1,33 => 311053
  | 1,34 => 235834
  | 1,35 => 237122
  | 1,36 => 202205
  | 1,37 => 205740
  | 1,38 => 226950
  | 1,39 => 668885
  | 1,40 => 599238
  | 1,41 => 2031701
  | 1,42 => 2351542
  | 1,43 => 11541516
  | 1,44 => 5295387
  | 1,45 => 5997680
  | 2,29 => 7645
  | 2,30 => 6454
  | 2,31 => 5383
  | 2,32 => 4323
  | 2,33 => 3358
  | 2,34 => 2593
  | 2,35 => 2679
  | 2,36 => 2395
  | 2,37 => 2680
  | 2,38 => 3300
  | 2,39 => 12693
  | 2,40 => 12436
  | 2,41 => 44325
  | 2,42 => 40140
  | 2,43 => 147328
  | 2,44 => 79799
  | 2,45 => 105076
  | _,_ => 0
def lateCredit (i q : ℕ) :=
  match i,q with
  | 0,29 => 10770987
  | 0,30 => 5603177
  | 0,31 => 2795231
  | 0,32 => 1339602
  | 0,34 => 1206275
  | 0,37 => 350071
  | 1,29 => 5276783
  | 1,30 => 3025997
  | 1,31 => 1664101
  | 1,32 => 879026
  | 1,33 => 446675
  | 1,34 => 218668
  | 1,35 => 103290
  | 1,37 => 90538
  | 1,40 => 25723
  | _,_ => 0

def optionRow (small old : Bool) (i q : ℕ) :=
  OrbitPrices.reduced i q - (if small then earlyCredit i q else 0) +
    (allocation i q).gap + (allocation i q).prune +
    ((allocation i q).late - (if old then lateCredit i q else 0))
def sumTicks (small old : Bool) :=
  ∑ k : Fin 3,∑ e ∈ range 98,optionRow small old k.val (e+1)
theorem lateOnly : (sumTicks false true:ℚ)/2^20 + OrbitPrices.reserve ≤ 1005 := by
  rw [show sumTicks false true = 1053415525 by decide +kernel]
  norm_num [OrbitPrices.reserve,correction]
theorem earlyOnly : (sumTicks true false:ℚ)/2^20 + OrbitPrices.reserve ≤ 991 := by
  rw [show sumTicks true false = 1038785504 by decide +kernel]
  norm_num [OrbitPrices.reserve,correction]
theorem allThree : (sumTicks true true:ℚ)/2^20 + OrbitPrices.reserve ≤ 959 := by
  rw [show sumTicks true true = 1004989360 by decide +kernel]
  norm_num [OrbitPrices.reserve,correction]

theorem priced (small old : Bool) (ceiling : ℚ)
    (fits : (sumTicks small old:ℚ)/2^20 + OrbitPrices.reserve ≤ ceiling)
    (extra : Fin 3 → ℕ → ℚ) (early : ∀ k i, i < 98 → EarlyQuote k (i+1) (extra k i))
    (complete : ∀ k i (h : i < 98), (early k i h).complete ≤
      ((OrbitPrices.reduced k.val (i+1) - (if small then earlyCredit k.val (i+1) else 0) : ℕ):ℚ) / 2^20)
    (late : ∀ k e, e < 98 → grouped k e ≤
      (((allocation k.val (e+1)).late - (if old then lateCredit k.val (e+1) else 0) : ℕ):ℚ) / 2^20)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, extra k i) ≤ OrbitPrices.reserve) :
    largeBill (during deepRate) ≤ ceiling/10^6 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<10^6),mul_comm,billIdentity]
  refine le_trans ?_ fits
  refine le_trans ?_ (add_le_add_right corr ((sumTicks small old:ℚ)/2^20))
  unfold sumTicks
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
  linarith only [e.cover,g,e.gapOK,e.skipOK,l]
#print axioms priced
#print axioms allThree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitSpare
