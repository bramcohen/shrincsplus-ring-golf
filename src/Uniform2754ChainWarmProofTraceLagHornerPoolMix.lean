import Uniform2754ChainWarmProofTraceLagHornerApplyEq
import Uniform2754ChainWarmProofTraceLagHornerPoolFunding
import Uniform2754ChainWarmProofTraceLagHornerMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Forward.RoundedRates.Send.Sleep
open Finset Polynomial
open WarmCore.Intake.Light
open WarmCore.Intake.Light.Lag.Horner
open WarmCore.Intake.Light.Lag.Horner.Choice.Pool
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

theorem gearedPaid {q k : ℕ} (a h d : ℕ) (B : Lag.PriceBook)
    (W : WarmCore.Intake.Occupancy) (R : List (Lag.Point × ℕ))
    (hr : ∀ v ∈ R,v ∈ Lag.records q W) (hk : k ≤ q) :
    Pays (fun x => geared x 1 q d k a h R B)
      (geared 0 1 q d k 0 0 R B * Choice.Pool.envelope q k a) := by
  induction R with
  | nil => exact void _
  | cons y ys ih =>
    obtain ⟨s,v⟩ := y
    have hy := hr (s,v) (by simp)
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hy
    obtain ⟨hj,hi,hf,hg,hc,hF,hG,hC,_⟩ := cohort_mem (q:=q) (k:=j) (W:=W) (s:=s) (v:=v) hj
    have paid := earlyPaid k a h d B s (by rwa [hj]) hf hg hc hF hG hC hk
    obtain ⟨A,hA,ha⟩ := Choice.Pool.scale v paid
    obtain ⟨D,hD,hd⟩ := ih (fun w hw => hr w (by simp [hw]))
    simp only [geared,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
    exact ⟨A+D,Choice.add hA hD,by intro x; rw [eval_add,←ha,←hd];rfl⟩

theorem gradedPaid {q k : ℕ} (a h d p : ℕ) (B : Lag.PriceBook)
    (W : WarmCore.Intake.Occupancy) (hk : k ≤ q) (hp : p≤q-(k+a)) :
    graded 1 q d k a h (Lag.records q W) B p ≤
      graded 1 q d k 0 0 (Lag.records q W) B 0 * (Choice.Pool.envelope q k a).coeff p := by
  obtain ⟨A,hA,ha⟩ := gearedPaid a h d B W _ (fun _ hv => hv) hk
  simp only [gradedEq] at ha
  rw [←degreeCoeff _ _ _ _ _ _ _ _ _ hp,Choice.via_eval ha]
  have h := Choice.coeff hA p
  rw [gradedEq,←coeff_zero_eq_eval_zero,degreeCoeff _ _ _ _ _ _ _ _ _ (Nat.zero_le _),
    coeff_natCast_mul,Nat.cast_id] at h
  exact h

#print axioms gradedPaid

def held (q j : ℕ) (W : WarmCore.Intake.Occupancy) :=
  ((Lag.cohort q j W).map Prod.snd).sum

noncomputable def flatPrice (q k : ℕ) (B : Lag.PriceBook) (W : WarmCore.Intake.Occupancy) :=
  ∑ j ∈ range (q+1),held q j W * Choice.Pool.spread q k j B

theorem flatBound {q k : ℕ} (d : ℕ) (B : Lag.PriceBook)
    (W : WarmCore.Intake.Occupancy) (hk : k ≤ q) :
    graded 1 q d k 0 0 (Lag.records q W) B 0 ≤ flatPrice q k B W := by
  rw [←degreeCoeff _ _ _ _ _ _ _ _ _ (Nat.zero_le _),coeff_zero_eq_eval_zero,←gradedEq]
  change geared _ _ _ _ _ _ _ ((List.range (q+1)).flatMap (fun j => Lag.cohort q j W)) _ ≤ _
  rw [gearedRecords,flatPrice]
  apply sum_le_sum
  intro j _
  suffices ∀ R : List (Lag.Point × ℕ), (∀ z ∈ R,z ∈ Lag.cohort q j W) →
      geared 0 1 q d k 0 0 R B ≤ (R.map Prod.snd).sum * Choice.Pool.spread q k j B by
    exact this _ fun _ hz => hz
  intro R
  induction R with
  | nil => simp [geared]
  | cons z zs ih =>
    intro hr
    obtain ⟨s,v⟩ := z
    obtain ⟨hj,hi,hf,hg,hc,_,hG,hC,_⟩ := cohort_mem (hr (s,v) (by simp))
    have h := front_bound k d B s (by rwa [hj]) hf hg hc hG hC hk
    rw [hj] at h
    simp only [geared,List.map_cons,List.sum_cons,add_mul]
    exact add_le_add (Nat.mul_le_mul_left v h) (ih fun _ hw => hr _ (by simp [hw]))

#print axioms flatBound

noncomputable def poolQuote (q cap k a p : ℕ) (B : Lag.PriceBook)
    (W : WarmCore.Intake.Occupancy) (Z : Tables) :=
  (if k ≤ cap then applyPrices q cap k 0 0 0 B Z else flatPrice q k B W) *
    (payout (q-k) 2 a * payout (q-k) 3 p)

theorem poolQuoteBound {q cap k : ℕ} (a h d p : ℕ) (B : Lag.PriceBook)
    (W : WarmCore.Intake.Occupancy) (Z : Tables)
    (ok : ValidTables q cap 1 d W Z)
    (hc : cap ≤ q) (hl : cap < 26) (hk : k ≤ q) (hp : p≤q-(k+a)) :
    graded 1 q d k a h (Lag.records q W) B p ≤ poolQuote q cap k a p B W Z := by
  apply le_trans (gradedPaid a h d p B W hk hp)
  rw [poolQuote,envelopeEq]
  apply Nat.mul_le_mul_right
  split
  · rw [Lag.Horner.action _ _ _ _ _ _ _ _ (by omega)]
    exact tableUpper _ _ _ _ _ _ _ _ W B Z ok hc hl (by omega) le_rfl (Nat.zero_le _)
  · exact flatBound d B W hk

#print axioms poolQuoteBound
