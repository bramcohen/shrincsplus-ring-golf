import Uniform2754ChainRimWarmLift
import Uniform2754ChainRimSix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Assignment Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

def kernel (t s R n H c : ℕ) (cs : List Assignment.Block) (D j : ℕ) : ℚ :=
  ((D.factorial * R.descFactorial s : ℕ):ℚ) * Assignment.aggregate cs (fun a k =>
    if a=D then Signed.mix (sleepers t (n-(D+s)) (H-k-s)) (ChainRim.price c) j else 0)

def cost (ctx : Context) (s D j : ℕ) :=
  kernel (ctx.dark-(ctx.common+ctx.extra)) s ctx.extra ctx.dark ctx.recent ctx.active ctx.blocks D j

theorem aggregateLe (cs : List Assignment.Block) (hc : ∀ b ∈ cs,0 ≤ b.u)
    (f g : Eval) (h : ∀ i j,f i j ≤ g i j) :
    Assignment.aggregate cs f ≤ Assignment.aggregate cs g := by
  induction cs generalizing f g with
  | nil => exact h ..
  | cons b cs ih =>
    rw [Assignment.aggregate,Assignment.aggregate,category,category]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (ih (fun t ht => hc t (by simp [ht])) _ _ (fun _ _ => h ..))
        (pow_nonneg (hc b (by simp)) _)) (by positivity)

theorem bounds (t s R n H c D j : ℕ) (cs : List Assignment.Block) (hc : ∀ b ∈ cs,0 ≤ b.u) :
    0 ≤ kernel t s R n H c cs D j ∧ kernel t s R n H c cs D j ≤ kernelCost s R n H c cs D j := by
  unfold kernel kernelCost
  constructor
  · refine mul_nonneg (by positivity) (PackedRow.aggregateNN _ hc _ ?_)
    intro a k
    split
    · exact sleepingNN ..
    exact le_rfl
  refine mul_le_mul_of_nonneg_left (aggregateLe _ hc _ _ ?_) (by positivity)
  intro a k
  split
  · exact priceAllHot ..
  exact le_rfl

theorem saturated (t n k c j : ℕ) (hc : 6 ≤ c) :
    Signed.mix (sleepers t n k) (ChainRim.price c) j = pulse0 j := by
  have e : ChainRim.price c = pulse0 := by
    funext i
    simp [ChainRim.price,hc]
  rw [e,pulseMix]
  simp [pulse0,sleepers,tiers,unspentFee]

theorem kernelSix (q c s R N a D j : ℕ) (cs : List Assignment.Block) :
    kernel (q-c-(N+R)) s R (q-c) (q-c-N+a) c cs D j =
      kernel (q-min 6 c-(N+R)) s R (q-min 6 c) (q-min 6 c-N+a) (min 6 c) cs D j := by
  by_cases h : 6 ≤ c
  · rw [min_eq_left h]
    simp only [kernel,saturated _ _ _ _ _ h,saturated _ _ _ 6 _ le_rfl]
  rw [min_eq_right (by omega)]

