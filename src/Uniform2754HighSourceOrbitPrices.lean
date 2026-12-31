import Uniform2754HighSourceBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitPrices
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
def reduced (i q : ℕ) :=
  match i,q with
  | 0,29 => 17921880
  | 0,30 => 13342694
  | 0,31 => 9742748
  | 0,32 => 6806528
  | 0,33 => 4608271
  | 0,34 => 3147041
  | 0,35 => 10076148
  | 0,36 => 5433552
  | 0,37 => 3061781
  | 0,38 => 1765280
  | 0,39 => 1978653
  | 0,40 => 1340333
  | 0,41 => 2366059
  | 0,42 => 2136754
  | 0,43 => 8260901
  | 0,44 => 10676248
  | 0,45 => 4099466
  | 0,46 => 3822577
  | 0,47 => 2814099
  | 0,48 => 1542049
  | 0,49 => 1780159
  | 0,50 => 858252
  | 0,51 => 418684
  | 0,52 => 458588
  | 0,53 => 513694
  | 0,54 => 260560
  | 0,55 => 125300
  | 0,56 => 90981
  | 0,57 => 27588
  | 0,58 => 8520
  | 0,59 => 2828
  | 0,60 => 1845
  | 0,61 => 1163
  | 0,62 => 630
  | 0,63 => 484
  | 0,64 => 446
  | 0,65 => 437
  | 0,66 => 436
  | 0,67 => 436
  | 0,68 => 436
  | 1,29 => 7539976
  | 1,30 => 6161786
  | 1,31 => 4978018
  | 1,32 => 3867766
  | 1,33 => 2865545
  | 1,34 => 2108648
  | 1,35 => 8518852
  | 1,36 => 5066669
  | 1,37 => 3140352
  | 1,38 => 1975789
  | 1,39 => 2425911
  | 1,40 => 1782249
  | 1,41 => 4079851
  | 1,42 => 3838467
  | 1,43 => 19499718
  | 1,44 => 26666203
  | 1,45 => 16715114
  | 1,46 => 13735845
  | 1,47 => 14583226
  | 1,48 => 9795006
  | 1,49 => 15636621
  | 1,50 => 9550159
  | 1,51 => 5185333
  | 1,52 => 4944104
  | 1,53 => 7935766
  | 1,54 => 4201472
  | 1,55 => 2096505
  | 1,56 => 1698095
  | 1,57 => 561124
  | 1,58 => 184806
  | 1,59 => 60911
  | 1,60 => 33979
  | 1,61 => 19794
  | 1,62 => 6334
  | 1,63 => 2207
  | 1,64 => 960
  | 1,65 => 588
  | 1,66 => 482
  | 1,67 => 453
  | 1,68 => 446
  | 1,69 => 444
  | 1,70 => 444
  | 1,71 => 444
  | 1,72 => 444
  | 2,29 => 69755
  | 2,30 => 57940
  | 2,31 => 47934
  | 2,32 => 38298
  | 2,33 => 29130
  | 2,34 => 21815
  | 2,35 => 91849
  | 2,36 => 56322
  | 2,37 => 36598
  | 2,38 => 24967
  | 2,39 => 40782
  | 2,40 => 32597
  | 2,41 => 98164
  | 2,42 => 96699
  | 2,43 => 567724
  | 2,44 => 604038
  | 2,45 => 806966
  | 2,46 => 234866
  | 2,47 => 218228
  | 2,48 => 174904
  | 2,49 => 379567
  | 2,50 => 282360
  | 2,51 => 224793
  | 2,52 => 302869
  | 2,53 => 331985
  | 2,54 => 158136
  | 2,55 => 72497
  | 2,56 => 80260
  | 2,57 => 26915
  | 2,58 => 9193
  | 2,59 => 3329
  | 2,60 => 1926
  | 2,61 => 1308
  | 2,62 => 712
  | 2,63 => 528
  | 2,64 => 472
  | 2,65 => 457
  | 2,66 => 452
  | 2,67 => 452
  | 2,68 => 452
  | 2,69 => 452
  | 2,70 => 452
  | 2,71 => 452
  | 2,72 => 452
  | 2,73 => 452
  | _,_ => (allocation i q).complete

def current (i q : ℕ) :=
    reduced i q + (allocation i q).gap + (allocation i q).prune
def ticks := ∑ k : Fin 3, ∑ i ∈ range 98, (current k.val (i+1) + (allocation k.val (i+1)).late)
theorem count : ticks = 1087211669 := by decide +kernel
def reserve := correction + 7942808460/(2:ℚ)^40
theorem price : (ticks:ℚ) / 2^20 + reserve ≤ 1037 := by
  rw [count]
  norm_num [reserve,correction]

theorem repriced (extra : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → EarlyQuote k (i+1) (extra k i))
    (joint : ∀ k i (h : i < 98), (early k i h).complete ≤ reduced k.val (i+1) / (2:ℚ)^20)
    (late : ∀ k e, e < 98 → LateBound k e)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, extra k i) ≤ reserve) :
    largeBill (during deepRate) ≤ 1037/10^6 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<10^6),mul_comm,billIdentity]
  refine le_trans ?_ price
  refine le_trans ?_ (add_le_add_right corr ((ticks:ℚ)/2^20))
  unfold ticks
  push_cast
  simp only [sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro i hi
  have l := late k i (mem_range.mp hi)
  unfold LateBound at l
  let e := early k i (mem_range.mp hi)
  have g : e.complete ≤ reduced k.val (i+1) / (2:ℚ)^20 := joint k i (mem_range.mp hi)
  unfold current
  push_cast
  linarith only [e.cover,g,e.gapOK,e.skipOK,l]
#print axioms repriced
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitPrices
