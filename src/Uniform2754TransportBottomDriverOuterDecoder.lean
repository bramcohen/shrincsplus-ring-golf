import Uniform2754TransportBottomDriverMiddleIndex
import Alias29ColumnClassify
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
noncomputable section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
variable {K C : Type} [Fintype C]
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Input) (adv : K → C → Adv Salt ShrincsGolf.Message Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)


open _root_.Uniform2754.Compiler.Tape (Model)

variable {I : Type} [Fintype I] (μ : K → Law I) (b : K → I → _root_.Uniform2754.Compiler.Tape.Model Q)

theorem comparison_of_index (raw : K → ℝ≥0∞) (side : K → ℚ)
    (decomp : ∀ k, amount k ≤ ENNReal.ofReal (tableCost Q μ b k : ℝ) + raw k)
    (debit : ∀ k, ENNReal.ofReal (side k : ℝ) + raw k ≤ gap k)
    (main : ∀ L, Stopped.permitted (Q-2) L → ∀ w k (h : strong (fail k)),
      Nonempty (Split.IndexGroups (coin k) (fun i => (postedMasked (v k i) (fail k) h).game)
        (adv k) Q L w (μ k) (b k) (side k)))
    (rare : ∀ w k, ¬strong (fail k) → ∀ h : usable (fail k),
      Nonempty (Split.IndexGroups (coin k) (fun i => Wide.Scan2754.game (Wide.data h) (v k i))
        (adv k) Q (2^40) w (μ k) (b k) (side k +
          (coin k).ev (fun i => 1 - (Wide.Scan2754.tries h (v k i).t)^(n k i)))))
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Comparison fail coin v adv n Q amount gap := by
  have pass (k : K) (x : ℚ) (h : baselineCost Q μ b k - side k ≤ x) :
      amount k ≤ ENNReal.ofReal (x:ℝ) + gap k := by
    refine (decomp k).trans ?_
    have c := (table_bound Q μ b k).trans (sub_le_iff_le_add.mp h)
    have u : ENNReal.ofReal (tableCost Q μ b k:ℝ) ≤ ENNReal.ofReal ((x + side k:ℚ):ℝ) := ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr c)
    rw [Rat.cast_add] at u
    refine (add_le_add (u.trans ENNReal.ofReal_add_le) (le_refl (raw k))).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (debit k)
  refine ⟨?_,?_,other⟩
  · intro L hl w k h
    obtain ⟨p⟩ := main L hl w k h
    exact pass k _ (Split.indexed_le _ _ _ _ _ _ _ _ _ p)
  · intro w k ns h
    obtain ⟨p⟩ := rare w k ns h
    apply pass
    rw [rareCost,RootGame.add]
    apply sub_le_iff_le_add.mp
    rw [sub_sub]
    exact Split.indexed_le _ _ _ _ _ _ _ _ _ p
end
noncomputable section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open Projection _root_.Alias29.TableRun
namespace Physical
def decoder (v : Input) (f : Failures) :=
  if h : strong f then screened (Draw2754.check (postedMasked v f h).m v.t) ∘ numberOf
  else if z : usable f then screened (Wide.Scan2754.good (Wide.data z) v.t) ∘ numberOf
  else fun _ => none
theorem game_equiv (g : Game Answer) : accDist (config g) = drawIf g.acc g.dist := by
  unfold accDist drawIf
  simp only [map_eq_pure_bind]
  rfl
theorem normal_decoder (v : Input) (f : Failures) (h : strong f) :
    𝒮[accDist (config (postedMasked v f h).game)] = 𝒮[decodeLaw (decoder v f)] := by
  rw [decoder,dif_pos h,game_equiv]
  exact Projection.lawFor _ (Draw2754.exists_live (postedMasked v f h).m v.t)
theorem rare_decoder (v : Input) (f : Failures) (h : ¬strong f) (z : usable f) :
    𝒮[accDist (config (Wide.Scan2754.game (Wide.data z) v))] = 𝒮[decodeLaw (decoder v f)] := by
  rw [decoder,dif_neg h,dif_pos z,game_equiv]
  exact Projection.lawFor _ (Wide.Scan2754.exists_live (Wide.data z) v.t)
end Physical
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
