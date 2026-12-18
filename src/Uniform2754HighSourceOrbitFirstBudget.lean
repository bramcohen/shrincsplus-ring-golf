import Uniform2754HighSourceOrbitFirstPricing
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Direct
open Contacts Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 21000

def gapTicks : ℕ → ℕ → ℕ
  | 0,29 => 2209774
  | 0,30 => 1902919
  | 0,31 => 1703645
  | 0,32 => 1300638
  | 0,33 => 1008164
  | 0,34 => 844371
  | 0,35 => 742661
  | 0,36 => 657042
  | 0,37 => 505284
  | 0,38 => 377417
  | 0,39 => 349662
  | 0,40 => 240109
  | 0,41 => 230841
  | 0,42 => 174925
  | 0,43 => 167823
  | 0,44 => 111594
  | 0,45 => 125980
  | 0,46 => 78261
  | 0,47 => 110855
  | 0,48 => 64344
  | 0,49 => 39952
  | 0,50 => 34788
  | 0,51 => 33204
  | 0,52 => 27565
  | 0,53 => 66524
  | 0,54 => 38183
  | 0,55 => 21054
  | 0,56 => 11885
  | 0,57 => 7601
  | 0,58 => 5685
  | 0,59 => 4744
  | 0,60 => 4391
  | 0,61 => 5308
  | 0,62 => 4308
  | 0,63 => 3814
  | 0,64 => 3542
  | 0,65 => 3439
  | 0,66 => 3417
  | 0,67 => 3429
  | 0,68 => 3476
  | 1,29 => 799785
  | 1,30 => 711328
  | 1,31 => 652011
  | 1,32 => 606957
  | 1,33 => 484974
  | 1,34 => 389755
  | 1,35 => 353108
  | 1,36 => 331222
  | 1,37 => 323953
  | 1,38 => 263295
  | 1,39 => 256894
  | 1,40 => 185691
  | 1,41 => 196395
  | 1,42 => 170012
  | 1,43 => 160758
  | 1,44 => 124424
  | 1,45 => 182888
  | 1,46 => 124692
  | 1,47 => 244663
  | 1,48 => 138684
  | 1,49 => 83885
  | 1,50 => 59734
  | 1,51 => 46707
  | 1,52 => 36239
  | 1,53 => 148348
  | 1,54 => 90299
  | 1,55 => 53664
  | 1,56 => 31445
  | 1,57 => 18575
  | 1,58 => 13292
  | 1,59 => 11587
  | 1,60 => 9450
  | 1,61 => 27379
  | 1,62 => 14522
  | 1,63 => 8343
  | 1,64 => 5922
  | 1,65 => 4923
  | 1,66 => 4701
  | 1,67 => 4917
  | 1,68 => 5609
  | 1,69 => 12266
  | 1,70 => 18262
  | 1,71 => 29441
  | 1,72 => 38557
  | 2,29 => 9045
  | 2,30 => 8296
  | 2,31 => 7732
  | 2,32 => 7474
  | 2,33 => 6600
  | 2,34 => 5804
  | 2,35 => 5378
  | 2,36 => 5228
  | 2,37 => 5136
  | 2,38 => 5018
  | 2,39 => 5013
  | 2,40 => 4400
  | 2,41 => 4582
  | 2,42 => 4383
  | 2,43 => 4401
  | 2,44 => 4105
  | 2,45 => 5003
  | 2,46 => 4407
  | 2,47 => 6445
  | 2,48 => 4897
  | 2,49 => 4168
  | 2,50 => 3830
  | 2,51 => 3635
  | 2,52 => 3518
  | 2,53 => 5169
  | 2,54 => 4332
  | 2,55 => 3902
  | 2,56 => 3631
  | 2,57 => 3482
  | 2,58 => 3427
  | 2,59 => 3421
  | 2,60 => 3376
  | 2,61 => 3814
  | 2,62 => 3540
  | 2,63 => 3406
  | 2,64 => 3348
  | 2,65 => 3327
  | 2,66 => 3322
  | 2,67 => 3327
  | 2,68 => 3345
  | 2,69 => 3484
  | 2,70 => 3608
  | 2,71 => 3884
  | 2,72 => 4397
  | 2,73 => 7485
  | _,_ => 0

def earlyPrice (k : Fin 3) (q : ℕ) :=
  (allocation k.val q).complete + gapTicks k.val q + (allocation k.val q).prune
def ticks := ∑ k : Fin 3,∑ i∈range 98,(earlyPrice k (i+1)+(allocation k.val (i+1)).late)
def reserve : ℚ := correction + 7942808460/2^40

theorem tickTotal : ticks=1603515898 := by decide +kernel
theorem revised (slip : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) →
      weighted HighSource.before k (i+1) ≤ (earlyPrice k (i+1):ℚ)/2^20 + slip k i)
    (late : ∀ k e, AtEndpoint k e → EndpointQuote k e)
    (enough : (∑ k : Fin 3,∑ i ∈ range 98,if Active k (i+1) then slip k i else 0)
      ≤ reserve) :
    largeBill (during deepRate) ≤
      ((ticks:ℚ)/2^20 + reserve)/10^6 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<10^6),mul_comm,billIdentity]
  refine le_trans ?_ (add_le_add_right enough _)
  unfold ticks
  push_cast
  simp only [sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro i hi
  have left : weighted HighSource.before k (i+1) ≤ (earlyPrice k (i+1):ℚ)/2^20 +
      (if Active k (i+1) then slip k i else 0) := by
    by_cases a : Active k (i+1)
    · rw [if_pos a];exact early k i (mem_range.mp hi) a
    rw [weighted,if_neg a,if_neg a]
    positivity
  have right : grouped k i ≤ ((allocation k.val (i+1)).late:ℚ)/2^20 := by
    by_cases a : AtEndpoint k i
    · exact (groupLift k i).trans (late k i a)
    have g : grouped k i=0 := by
      apply sum_eq_zero
      intro j hj
      by_cases m : dest k (j+1)=i
      · have n : ¬Active k (j+1) := fun r => a ⟨j,mem_range.mp hj,r,m⟩
        simp only [if_pos m,weighted,if_neg n]
      exact if_neg m
    rw [g]
    positivity
  linarith only [left,right]
#print axioms revised
theorem upper : (ticks:ℚ)/2^20 + reserve ≤ 1529268/1000 := by
  rw [tickTotal]
  norm_num [reserve,correction]
#print axioms upper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Direct
