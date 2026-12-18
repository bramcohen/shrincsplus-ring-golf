import RootPrefixWindow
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

variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (a : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (a k))
    (w : Row) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest)


theorem prefixAll {v u : ℚ} (hv : 1 ≤ v) (hu : 0 ≤ u)
    (budget : v*(323/1000)+u ≤ 1) (test : HighTail.Bands.checks v)
    (p : ℚ) (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ PrefixMean.rest + Net.reclaim u)
    (hp : extendedBill range13 z ≤ PrefixMean.pool + Net.reclaim u)
    (later : extendedBill four z ≤ PrefixMean.late + Net.reclaim u)
    (inputs : ∀ w (hw : w ∈ tightTable), 380688 ≤ q → (w.lo ≤ q ∨ w = tightG) →
      q ≤ w.hi → prefixInputs ν a F o w q oth adv p z (pos w hw))
    (zero : q < 380688 → p = 0) (one : p ≤ 1) :
    p ≤ q * (1/2^127) := by
  by_cases lo : q < 380688
  · rw [zero lo]; positivity
  by_cases hi : 2^127 ≤ q
  · apply one.trans
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hi
  have low := Nat.le_of_not_lt lo
  obtain ⟨w,hw,l,h⟩ : ∃ w ∈ tightTable, (w.lo ≤ q ∨ w = tightG) ∧ q ≤ w.hi := by
    by_cases early : q ≤ tightG.hi
    · exact ⟨tightG,by simp [tightTable],.inr rfl,early⟩
    obtain ⟨w,hw,l,h⟩ := tightCovered q
      ((show 761376 ≤ tightG.hi by decide +kernel).trans (Nat.lt_of_not_ge early).le)
      (Nat.lt_of_not_ge hi).le
    exact ⟨w,hw,.inl l,h⟩
  obtain ⟨b,hb⟩ := AllRows.coverage w hw
  exact prefixWindow ν a F o w q oth adv hw low l h hv hu budget test p z (pos w hw)
    (means z hm w hw) b hb (Prefix.allocated u hu z hz hp out later w b hb)
    (inputs w hw low l h)
#print axioms prefixAll
end
end Short2755.Primary.RootGame.CellChoice.Build
