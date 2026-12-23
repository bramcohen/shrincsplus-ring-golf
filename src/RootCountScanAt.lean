import RootCountScan
namespace Short2755.Primary.RootGame.CountCert
open Windows RateAudit Finset FitsCert Distinct ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option exponentiation.threshold 5000

attribute [local irreducible] Offer.pick Offer.failed Scan.gate acceptSplit

/-! UNTESTED. The count-certificate process of `scans` at any fuel `n`; at fuel 2^26 it is `scans` itself, and
it has positive success mass at every positive fuel. -/

variable {K : Type} [Fintype K]
variable (ν : Law K) (a : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (a k))

/-- UNTESTED. The scan process at fuel `n`. -/
def scansAt (n : ℕ) : Process (layout ν a) where
  step k f := play (F k) f n
  u k := play (F k) unitPay n
  ok k := play_unit (F k) n
  law k f := retry (o k) f n

/-- UNTESTED. At fuel 2^26 it is `scans`. -/
theorem scansAt_scans : scansAt ν a F o (2^26) = scans ν a F o := rfl

/-- UNTESTED. Positive success mass at fuel n+1. -/
theorem positiveAt (n : ℕ) (r : Row) :
    0 < (layout ν a).ν.ev (Prob (scansAt ν a F o (n+1)) r) := by
  have hs (k : K) : 0 < (scansAt ν a F o (n+1)).u k := by
    exact success (o k) n
  have ex : ∃ k, 0 < ν.wt k := by
    by_contra! h
    have e := sum_nonpos (s:=univ) (fun k _ => h k)
    rw [ν.unit] at e
    norm_num at e
  obtain ⟨k,hk⟩ := ex
  exact sum_pos' (fun i _ => mul_nonneg (ν.pos i) (pow_nonneg (hs i).le _))
    ⟨k,mem_univ _,mul_pos hk (pow_pos (hs k) _)⟩

/-- UNTESTED. Conditioning on success at fuel n+1, as `onSuccess`. -/
theorem onSuccessAt (n : ℕ) (r : Row) (g : K × Sample P → ℚ) :
    run (scansAt ν a F o (n+1)) r g / run (scansAt ν a F o (n+1)) r (fun _ => 1) =
      (model (updated (scansAt ν a F o (n+1)) r (positiveAt ν a F o n r)) r).ev g :=
  conditioned (scansAt ν a F o (n+1)) r (positiveAt ν a F o n r) g

/-- UNTESTED. The count bounds of `scanCounts` at fuel n+1. -/
theorem scanCountsAt (n : ℕ) (r : Row) (hr : r ∈ tightTable)
    (g : ℚ → ℚ) (hz : g 0 = 0) (hg : ∀ v, 0 ≤ v → 0 ≤ g v) :
    let c := run (scansAt ν a F o (n+1)) r (fun i => ∑ j, g (score (layout ν a) j i))
    c ≤ RootInactive.both r g ∧
      c / run (scansAt ν a F o (n+1)) r (fun _ => 1) ≤ RootInactive.both r g :=
  ⟨unnormalized (scansAt ν a F o (n+1)) r hr g hz hg,
    normalized (scansAt ν a F o (n+1)) r hr (positiveAt ν a F o n r) g hz hg⟩

#print axioms scansAt_scans
#print axioms positiveAt
#print axioms onSuccessAt
#print axioms scanCountsAt
end
end Short2755.Primary.RootGame.CountCert
