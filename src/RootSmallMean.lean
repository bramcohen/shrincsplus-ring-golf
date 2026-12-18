import RootMainOne
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
variable {Msg : Type} [DecidableEq Msg] (F : Frozen) {a : Bad} (o : Ordinary F a)
    (oth : ProbComp Bool) (adv : Adv Salt Msg Digest) (q L N : ℕ)
local notation "A" => oracleAcc F
local notation "D" => goodDigest F o
local notation "R" => params (2^26) A D oth
local notation "U" => tapeSample (2^26) A D oth adv q L N
open CountCert
theorem averageNN (a : Bad) (n : ℕ) : 0 ≤ PrefixMean.average a n := by
  unfold PrefixMean.average
  apply sum_nonneg
  intro j _
  have hl : (Zm:ℚ) ≤ weight a := by exact_mod_cast (liveMass a).1
  have hu : (weight a:ℚ) ≤ Z := by exact_mod_cast (liveMass a).2
  by_cases h : j ∈ live a
  · have e : (draw a).wt j = Distinct.rate (weight a) (cls j) := if_pos h
    dsimp only
    rw [e]
    have safe := (control hl hu (cls j)).1
    exact mul_nonneg safe.lo (PrefixMean.zeroLess safe.lo (safe.hi.trans (by norm_num)) _ _)
  · have e : (draw a).wt j = 0 := if_neg h
    rw [e,zero_mul]

theorem densityMean [Fintype Msg] :
    (U).law.ev (fun i => density F a (((U).out i).1 ++ ((U).out i).2.1)) ≤
      PrefixMean.average a (L+N) := by
  have h := blindTapeLaw (2^26) A D oth adv q L N (density F a) (densityPos F a)
  have e (t : List Digest) : cov R (physical (decode F)) t =
      ENNReal.ofReal (density F a t : ℝ) := covNow R a (decode F) (goodGives F o) t
  have eq := (h.trans (ev_cat R L N (fun t => ENNReal.ofReal (density F a t : ℝ)))).trans
    (show expectedValue (sampleList (R).dist (L+N)) (fun t => ENNReal.ofReal (density F a t : ℝ)) =
      ENNReal.ofReal (PrefixMean.average a (L+N) : ℝ) by
      rw [←funext e,covMean R a (decode F) (goodGives F o)])
  exact (Rat.cast_le (K:=ℝ)).mp ((ENNReal.ofReal_le_ofReal_iff
    (Rat.cast_nonneg.mpr (averageNN a (L+N)))).mp eq.le)
#print axioms densityMean
end
end Short2755.Primary.RootGame.Counter92
