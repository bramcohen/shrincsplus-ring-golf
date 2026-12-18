import RootFundLimit
import RootFundWindow
namespace Short2755.Primary.RootGame.CellChoice.Build
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
open Alt131.Bucket Distinct ShrincsGolfCandidate.CodeW Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open Counter92 (shared sharedCount sharedScan observe goodDigest goodGives Salt)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind detGame detBad)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
    (a : Bad) (F : Frozen) (o : Ordinary F a)
    (q : ℕ) (oth : ProbComp Bool) (adv : Adv Salt Msg Digest)

local notation "A" => Counter92.oracleAcc F
local notation "D" => goodDigest F o
local notation "R" => Counter92.params (2^26) A D oth

theorem fundKey
    (low : 100 ≤ q) (hi : q ≤ 2^127)
    (hc : expectedValue oth (fun b => ind (b = true)) ≤ ENNReal.ofReal (Alt131.c:ℝ))
    {v u : ℚ} (hv : 1 ≤ v) (hu : 0 ≤ u)
    (test : PrefixMean.endpoints v u)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ PrefixMean.rest + Net.reclaim u)
    (hp : extendedBill range13 z ≤ PrefixMean.pool + Net.reclaim u)
    (later : extendedBill four z ≤ PrefixMean.late + Net.reclaim u) :
    Pr[detBad (Counter92.physical (Counter92.decode F)) | detGame R adv q (2^40)] ≤
      ENNReal.ofReal (Prefix.ceiling q:ℝ) := by
  by_cases large : 380688 ≤ q
  case neg =>
    have hi : q ≤ 380688 := by omega
    have hw : tightG ∈ tightTable := by simp [tightTable]
    have m := (le_add_of_nonneg_right (pos _ hw)).trans (means z hm tightG hw)
    have h := PrefixMean.completeEndpoints oneKey (fun _ => a) tightG hw m hv hu test ()
    rw [Counter92.capGame adv q (2^40) R (by omega)]
    refine (Counter92.rawBound F o oth adv q q 8 hc).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (Rat.cast_le (K:=ℝ)).mpr ((Counter92.shortRaw F o oth adv q hi).trans
      ((shortPrice q (by omega) hi a h).trans ((Prefix.ceilingIff q _).mpr (loadShort q low))))
  obtain ⟨w,hw,l,h⟩ : ∃ w ∈ tightTable, (w.lo ≤ q ∨ w = tightG) ∧ q ≤ w.hi := by
    by_cases early : q ≤ tightG.hi
    · exact ⟨tightG,by simp [tightTable],.inr rfl,early⟩
    obtain ⟨w,hw,l,h⟩ := tightCovered q
      ((show 761376 ≤ tightG.hi by decide +kernel).trans (Nat.lt_of_not_ge early).le) hi
    exact ⟨w,hw,.inl l,h⟩
  let b : Unit → Bad := fun _ => a
  let f : Unit → Frozen := fun _ => F
  let ok : ∀ k, Ordinary (f k) (b k) := fun _ => o
  let t : Unit → ProbComp Bool := fun _ => oth
  let d : Unit → Adv Salt Msg Digest := fun _ => adv
  let r := Counter92.tapeSample (2^26) A D oth adv q (2^40) w.cap
  let p := r.law.ev (Counter92.rawOn F o oth adv q (2^40) w.cap)
  have pay : p ≤ (shared oneKey b f ok w (2^26) q (fun _ => A) (fun _ => D) t d).ev
      (measured b f ok w q t d) := by
    rw [Counter92.shared,jointLaw.ev]
    exact (RootGame.const (Counter92.key oneKey b f ok w) p).ge
  obtain ⟨mult,mem⟩ := AllRows.coverage w hw
  have hq := fundWindow oneKey b f ok w q t d hw large l h hv hu test p z
    (pos w hw) (means z hm w hw) mult mem (Prefix.allocated u hu z hz hp out later w mult mem)
    pay
  exact (Counter92.rawBound F o oth adv q (2^40) w.cap hc).trans
    (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr ((Prefix.ceilingIff q p).mpr hq)))
#print axioms fundKey
end
end Short2755.Primary.RootGame.CellChoice.Build
