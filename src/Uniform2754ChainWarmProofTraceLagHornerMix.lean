import Uniform2754ChainWarmProofTraceLagHornerGraded
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Forward.RoundedRates.Send.Sleep
open Finset Polynomial
open WarmCore.Intake.Light
open WarmCore.Intake.Light.Lag.Horner
open _root_.Uniform2754.Small.Packed (limb)
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

theorem degreeCoeff (y q d count a h p : ℕ) (R : List (Lag.Point × ℕ)) (F : Lag.PriceBook)
    (hp : p≤q-(count+a)) :
    (byDegree y q d count a h R F).coeff p = graded y q d count a h R F p := by
  rw [byDegree,finsetSum_coeff,sum_eq_single_of_mem p (mem_range.mpr (by omega))]
  · simp
  intro i _ ne
  simp [Ne.symm ne]

theorem gradedMix (y q d count a h p : ℕ) (W : WarmCore.Intake.Occupancy) (F : Lag.PriceBook)
    (hc : count ≤ q) (hp : p≤q-(count+a)) :
    graded y q d count a h (Lag.records q W) F p =
      ∑ k ∈ range (count+1),∑ t ∈ range (count-k+1),
        F (count-k) t * graded y q d count a h (Lag.cohort q k W) (selector t) p := by
  let Z : ℕ[X] := ∑ k ∈ range (count+1),∑ t ∈ range (count-k+1),
    Polynomial.C (F (count-k) t) * byDegree y q d count a h (Lag.cohort q k W) (selector t)
  have he : ∀ x, (byDegree y q d count a h (Lag.records q W) F).eval x = Z.eval x := by
    intro x
    rw [←gradedEq]
    change geared _ _ _ _ _ _ _ ((List.range (q+1)).flatMap (fun k => Lag.cohort q k W)) _ = _
    rw [gearedRecords]
    symm
    refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ hc)) ?_)
    · unfold Z
      simp only [eval_finsetSum,eval_mul,eval_C,←gradedEq]
      apply sum_congr rfl
      intro k _
      exact (gearedChannels _ _ _ _ _ _ _ _ _ _ (cohortIndex q k W)).symm
    intro k _ hn
    exact inactive _ _ _ _ _ _ _ _ _ _ (by simp only [mem_range] at hn;omega)
  rw [←degreeCoeff _ _ _ _ _ _ _ _ _ hp,Choice.via_eval he]
  simp only [Z,finsetSum_coeff,coeff_C_mul,degreeCoeff _ _ _ _ _ _ _ _ _ hp]

#print axioms gradedMix

abbrev Tables := ℕ → Lag.Horner.Rows

def ValidTables (q cap y d : ℕ) (W : WarmCore.Intake.Occupancy) (Z : Tables) : Prop :=
  ∀ k ≤ cap, ∃ D : Lag.Horner.Deck, Lag.cohort q k (Lag.Horner.restore D) = Lag.cohort q k W ∧
    Lag.Horner.Certifies q (cap-k) (decide (d≤1)) y (q-k) D (Z k)

def tabulated (q cap count a h p : ℕ) (F : Lag.PriceBook) (Z : Tables) :=
  ∑ k ∈ range (count+1),∑ t ∈ range (count-k+1),
    F (count-k) t * limb Lag.Horner.radix (Lag.Horner.row (Z k) t h)
      (Lag.Horner.address q (cap-k) p (count-k-t) (count-k-t+(a-h)))

theorem tableUpper (q cap y d count a h p : ℕ) (W : WarmCore.Intake.Occupancy) (F : Lag.PriceBook) (Z : Tables)
    (ok : ValidTables q cap y d W Z) (hq : cap≤q) (hl : cap<26)
    (hc : count+a≤cap) (ha : h≤a) (hp : p≤q-(count+a)) :
    graded y q d count a h (Lag.records q W) F p ≤ tabulated q cap count a h p F Z := by
  rw [gradedMix _ _ _ _ _ _ _ _ _ (by omega) hp,tabulated]
  apply sum_le_sum
  intro k hk
  have : k≤count := by simpa using hk
  obtain ⟨D,hd,he⟩ := ok k (by omega)
  apply sum_le_sum
  intro t ht
  have := mem_range.mp ht
  apply Nat.mul_le_mul_left
  have bound := gradedUpper (k:=k) (d:=d) (t:=t) (h:=h) (p:=p) (b:=count-k-t) (a:=a-h)
    he hd (by omega) (by omega) (by omega) (by omega)
  rwa [show k+(t+(count-k-t))=count by omega,show h+(a-h)=a by omega] at bound

#print axioms tableUpper
