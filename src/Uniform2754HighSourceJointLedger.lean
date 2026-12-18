import Uniform2754HighSourceBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
def reduced (i q : ℕ) :=
  match i,q with
  | 0,29 => 25049780
  | 0,30 => 18397909
  | 0,31 => 13303263
  | 0,32 => 9209808
  | 0,33 => 6156589
  | 0,34 => 4126753
  | 0,35 => 10871352
  | 0,36 => 5941767
  | 0,37 => 3424862
  | 0,38 => 2038624
  | 0,39 => 2433516
  | 0,40 => 1656374
  | 0,41 => 3110678
  | 0,42 => 2741299
  | 0,43 => 11025521
  | 0,44 => 13837632
  | 0,45 => 7360445
  | 0,46 => 6747030
  | 1,29 => 10905317
  | 1,30 => 8808217
  | 1,31 => 7076947
  | 1,32 => 5468699
  | 1,33 => 4016740
  | 1,34 => 2909727
  | 1,35 => 9248403
  | 1,36 => 5571863
  | 1,37 => 3535181
  | 1,38 => 2301784
  | 1,39 => 3062598
  | 1,40 => 2278274
  | 1,41 => 5517321
  | 1,42 => 5117216
  | 1,43 => 26322329
  | 1,44 => 34155778
  | 1,45 => 32542488
  | 1,46 => 31819896
  | 2,29 => 103906
  | 2,30 => 85526
  | 2,31 => 70747
  | 2,32 => 56483
  | 2,33 => 42586
  | 2,34 => 31395
  | 2,35 => 100800
  | 2,36 => 62770
  | 2,37 => 42108
  | 2,38 => 30128
  | 2,39 => 55416
  | 2,40 => 45592
  | 2,41 => 155787
  | 2,42 => 176093
  | 2,43 => 818319
  | 2,44 => 705804
  | 2,45 => 1119540
  | 2,46 => 880224
  | 2,52 => 499360
  | _,_ => (allocation i q).complete

def current (i q : ℕ) :=
    reduced i q + (allocation i q).gap + (allocation i q).prune
def ticks := ∑ k : Fin 3, ∑ i ∈ range 98, (current k.val (i+1) + (allocation k.val (i+1)).late)
theorem count : ticks = 1426764342 := by decide +kernel
theorem price : (ticks:ℚ) / 2^20 + correction ≤ 1361 := by
  rw [count]
  norm_num [correction]

theorem repriced (extra : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → EarlyQuote k (i+1) (extra k i))
    (joint : ∀ k i (h : i < 98), (early k i h).complete ≤ reduced k.val (i+1) / (2:ℚ)^20)
    (late : ∀ k e, e < 98 → LateBound k e)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, extra k i) ≤ correction) :
    largeBill (during deepRate) ≤ 1361/10^6 := by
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
