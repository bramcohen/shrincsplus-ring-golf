import Uniform2754ChainWarmProofTraceLagMomentEq
import Uniform2754ChainWarmProofTraceLagChannels
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send
namespace Sleep
open Send.Shared
open WarmCore.Intake.Light
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)


open WarmCore.Token (accumulate)

def selector (t : ℕ) : Lag.PriceBook := fun _ u => if t = u then 1 else 0

theorem accChannel (r n : ℕ) (K : ℕ → ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ)
    (h : ∀ u,f u = ∑ i ∈ range r,K i * g i u) :
    accumulate f n = ∑ i ∈ range r,K i * accumulate (g i) n := by
  simp only [accumulated,h,mul_sum]
  rw [sum_comm]

theorem earlyChannels (x y q d count a h : ℕ) (F : Lag.PriceBook) (s : Lag.Point) :
    Lag.earlyPack x y q d count a h F s =
      ∑ t ∈ range (count-s.k+1),F (count-s.k) t * Lag.earlyPack x y q d count a h (selector t) s := by
  unfold Lag.earlyPack
  dsimp only
  split
  · simp only [Lag.route]
    apply accChannel
    intro u
    apply accChannel
    intro v
    split
    next e =>
      apply accChannel
      intro z
      apply accChannel
      intro w
      split
      next he =>
        rw [sum_eq_single_of_mem (u+v) (mem_range.mpr (Nat.lt_succ_of_le e))]
        · simp only [selector,if_true,one_mul]
          ring
        intro i _ hn
        simp [selector,hn]
      next he => simp
    next e => simp
  next he => simp

def geared (x y q d count a h : ℕ) (R : List (Lag.Point × ℕ)) (F : Lag.PriceBook) :=
  (R.map fun v => v.2 * Lag.earlyPack x y q d count a h F v.1).sum

theorem gearedChannels (x y q d count a h k : ℕ) (F : Lag.PriceBook)
    (R : List (Lag.Point × ℕ)) (ok : ∀ r ∈ R,r.1.k = k) :
    geared x y q d count a h R F =
      ∑ t ∈ range (count-k+1),F (count-k) t * geared x y q d count a h R (selector t) := by
  induction R with
  | nil => simp [geared]
  | cons v R ih =>
    have e := earlyChannels x y q d count a h F v.1
    rw [ok v (by simp)] at e
    specialize ih (fun r hr => ok r (List.mem_cons_of_mem v hr))
    simp only [geared,List.map_cons,List.sum_cons,e,mul_sum,mul_add,sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    apply sum_congr rfl
    intro i _
    exact mul_left_comm ..

def beamPoly (x y q d count a h k : ℕ) (R : List (Lag.Point × ℕ)) : ℕ[X] :=
  ∑ t ∈ range (count-k+1),Polynomial.C
    (geared x y q d count a h R (selector t)) * Polynomial.X^t

theorem beamEq (x y q d count a h k T : ℕ) (R : List (Lag.Point × ℕ)) (ok : ∀ r ∈ R,r.1.k = k) :
    Lag.beam q d count a h R y x T = (beamPoly x y q d count a h k R).eval T := by
  change geared x y q d count a h R (fun _ t => T^t) = _
  rw [gearedChannels _ _ _ _ _ _ _ k _ _ ok,beamPoly,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  simp [mul_comm]

theorem beamRead (x y q d count a h k T : ℕ) (R : List (Lag.Point × ℕ)) (ok : ∀ r ∈ R,r.1.k = k)
    (bound : Lag.beam q d count a h R y x 1 < T) (t : ℕ) (ht : t ∈ range (count-k+1)) :
    limb T (Lag.beam q d count a h R y x T) t =
      geared x y q d count a h R (selector t) := by
  rw [beamEq _ _ _ _ _ _ _ k _ _ ok] at bound ⊢
  rw [polynomial_limb _ _ bound,beamPoly,finsetSum_coeff,sum_eq_single_of_mem t ht]
  · simp
  intro i _ hn
  simp [Ne.symm hn]

theorem gatherEq (B : WarmCore.Cube) (q d count a h k r y b : ℕ) (R : List (Lag.Point × ℕ))
    (ok : ∀ z ∈ R,z.1.k = k)
    (bound : Lag.beam q d count a h R y b 1 < b^(q-(count+a)+1)) :
    Lag.gather B q d count a h R k r y b =
      geared b y q d count a h R (Lag.packet B count r (b^(q-(count+a)+1))) := by
  rw [gearedChannels _ _ _ _ _ _ _ k _ _ ok,Lag.gather]
  rw [accumulated]
  apply sum_congr rfl
  intro t ht
  rw [←beamRead _ _ _ _ _ _ _ _ _ _ ok bound _ ht]
  exact mul_comm ..

#print axioms gatherEq

open WarmCore.Intake (Occupancy)

theorem cohortIndex (q k : ℕ) (W : Occupancy) (z : Lag.Point × ℕ)
    (hz : z ∈ Lag.cohort q k W) : z.1.k = k := by
  simp only [Lag.cohort,Lag.row,List.mem_flatMap,List.mem_filterMap] at hz
  obtain ⟨i,_,g,_,c,_,F,_,G,_,C,_,he⟩ := hz
  split at he
  · contradiction
  next =>
    rw [← Option.some.inj he] <;> rfl

theorem gearedRecords (q d count a h b y n : ℕ) (W : Occupancy) (F : Lag.PriceBook) :
    geared b y q d count a h ((List.range n).flatMap (fun k => Lag.cohort q k W)) F =
      ∑ k ∈ range n,geared b y q d count a h (Lag.cohort q k W) F := by
  induction n with
  | zero => simp [geared]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,sum_range_succ,←ih]
    simp [geared]

theorem inactive (q d count a h b y k : ℕ) (W : Occupancy) (F : Lag.PriceBook) (hk : count<k) :
    geared b y q d count a h (Lag.cohort q k W) F = 0 := by
  suffices ∀ R : List (Lag.Point × ℕ), (∀ z ∈ R,z.1.k = k) →
      geared b y q d count a h R F = 0 from this _ (cohortIndex _ _ _)
  intro R
  induction R with
  | nil => simp [geared]
  | cons z R ih =>
    intro ok
    specialize ih (fun w hw => ok w (List.mem_cons_of_mem z hw))
    have h₀ : Lag.earlyPack b y q d count a h F z.1 = 0 := by
      simp [Lag.earlyPack,ok z (by simp),not_le.mpr hk]
    simp only [geared,List.map_cons,List.sum_cons,h₀,mul_zero,zero_add] at ih ⊢
    exact ih

theorem channelEq (B : WarmCore.Cube) (q d count a h r y b : ℕ) (W : Occupancy)
    (hc : count ≤ q) (bound : ∀ k ∈ range (count+1),
      Lag.beam q d count a h (Lag.cohort q k W) y b 1 < b^(q-(count+a)+1)) :
    Lag.channel B q d count a h W r y b =
      geared b y q d count a h (Lag.records q W) (Lag.packet B count r (b^(q-(count+a)+1))) := by
  unfold Lag.channel
  rw [accumulated]
  change _ = geared b y q d count a h
    ((List.range (q+1)).flatMap (fun k => Lag.cohort q k W)) _
  rw [gearedRecords]
  apply Eq.trans _ (sum_subset (range_mono (Nat.succ_le_succ hc)) ?_)
  · apply sum_congr rfl
    intro k hk
    exact gatherEq _ _ _ _ _ _ _ _ _ _ _ (cohortIndex _ _ _) (bound _ hk)
  intro k _ hn
  exact inactive _ _ _ _ _ _ _ _ _ _ (by simp only [mem_range] at hn; omega)

def stridePoly (B : WarmCore.Cube) (q d count a h r y : ℕ) (R : List (Lag.Point × ℕ)) : ℕ[X] :=
  ∑ p ∈ range (q-(count+a)+1),∑ i ∈ range r,
    Polynomial.C (powerAt B q d count a h y p i R) * Polynomial.X ^ (p+(q-(count+a)+1)*i)

theorem spread (B : WarmCore.Cube) (q d count a h r y b T : ℕ) (R : List (Lag.Point × ℕ)) :
    geared b y q d count a h R (Lag.packet B count r T) = blend (q-(count+a)) b y
      (fun l p => Lag.batch B q d count p l a h R r T) := by
  induction R with
  | nil => simp [geared,Lag.batch,Lag.full,blend]
  | cons s R ih =>
    simp only [geared,Lag.batch,Lag.full,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,blendEarly,blendMul,blendAdd]

theorem strideEq (B : WarmCore.Cube) (q d count a h r y b : ℕ) (R : List (Lag.Point × ℕ)) :
    geared b y q d count a h R (Lag.packet B count r (b^(q-(count+a)+1))) =
      (stridePoly B q d count a h r y R).eval b := by
  simp only [spread,blend,fullMix,sum_mul,stridePoly,eval_finsetSum,eval_mul,eval_C,
    eval_pow,eval_X,powerAt,pow_add,pow_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  ring

#print axioms channelEq
#print axioms strideEq

theorem strideRead (B : WarmCore.Cube) (q d count a h r y b : ℕ) (W : Occupancy)
    (hc : count ≤ q) (bound : ∀ k ∈ range (count+1),
      Lag.beam q d count a h (Lag.cohort q k W) y b 1 < b^(q-(count+a)+1))
    (ok : geared 1 y q d count a h (Lag.records q W) (Lag.packet B count r (1^(q-(count+a)+1))) < b)
    (p i : ℕ) (hp : p < q-(count+a)+1) (hi : i<r) :
    limb b (Lag.channel B q d count a h W r y b) (p+(q-(count+a)+1)*i) =
      powerAt B q d count a h y p i (Lag.records q W) := by
  rw [channelEq _ _ _ _ _ _ _ _ _ _ hc bound]
  rw [strideEq] at ok ⊢
  rw [polynomial_limb _ _ ok]
  simp only [stridePoly,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem p (mem_range.mpr hp)]
  · rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp
    intro j hj hn
    split
    next e =>
      first | exact False.elim (hn (codeSplit hp hp e).1)
            | exact False.elim (hn (codeSplit hp hp e).1.symm)
    rfl
  intro z hz hn
  apply sum_eq_zero
  intro j _
  split
  next e =>
    first | exact False.elim (hn (codeSplit (mem_range.mp hz) hp e).2)
          | exact False.elim (hn (codeSplit hp (mem_range.mp hz) e).2.symm)
  rfl

#print axioms strideRead
