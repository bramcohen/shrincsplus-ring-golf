import Alias29ExternalLocal
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
variable {K Msg B : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg] [Fintype B]
    (ν : Law K) (keys : K → Key) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => (fun k => Key.model (keys k))
local notation "G" => (fun k => Model.game (U k))
local notation "M" => (fun k => Model.m (U k))
local notation "T" => (fun k => Model.t (U k))
local notation "I" => Space G adv q (2^40) w
local notation "R" => trial ν G adv q (2^40) w
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open ShrincsGolfCandidate.CodeW
def forecast (f : Fee) (j : Place) (i : I) :=
  feeAt (keys i.1) f j (history (keys i.1) (adv i.1) q w i.2)
theorem forecast_nn (f : Fee) (h : ∀ k n a, 0 ≤ f k n a) (j : Place) (i : I) :
    0 ≤ forecast keys adv q w f j i :=
  collect_nn _ (fun c H => ite_nonneg (h _ _ _) le_rfl) _ _ _

def HeaderBound := ∀ k n, umean (Bucket n) (header k n) ≤ extra k n

theorem header_at (h : HeaderBound) (u : Key) (j : Place) (n : ℕ) :
    batch (Load.conditionalDraw u.m u.t) (one u header j) n (fun _ => 0) default ≤
      Distinct.single (Reweighted.rate u.m.weight (Census.tier j))
        (if j ∈ u.m.allowed then extra (Census.tier j) else fun _ => 0) n 0 := by
  let g := if j ∈ u.m.allowed then extra (Census.tier j) else fun _ => 0
  rw [Load.conditioned]
  have bound (c : Place → ℕ) : umean (Body c) (one u header j c) ≤ g (c j) := by
    by_cases e : j ∈ u.m.allowed
    · unfold one g; simp only [if_pos e]
      exact (FitsCert.one (fun i => Bucket (c i)) j (header (Census.tier j) (c j))).le.trans (h _ _)
    · unfold one g; simp only [if_neg e]
      exact (umean_const _ _).le
  refine (Load.rollMono u.m.law bound _ _).trans_eq ?_
  refine (Distinct.first u.m.law j g n (fun _ => 0)).trans ?_
  refine Load.replaceRate _ _ _ _ ?_
  by_cases e : j ∈ u.m.allowed
  · exact Or.inl (u.m.exactRate j e)
  · exact Or.inr (if_neg e)

theorem header_forecast (hw : w ∈ tightTable) (h : HeaderBound) :
    (R).tape.ev (sumAt (forecast keys adv q w header)) ≤ 1/10^6 := by
  rw [trial_ev]
  refine le_trans (RootGame.mono ν ?_) (RootGame.const ν _).le
  intro k
  unfold sumAt
  rw [interchange]
  refine le_trans (b:=Distinct.total (2^40+w.cap)
    (fun l j => Reweighted.rate ((M) l).weight (Census.tier j))
    (masked Census.tier (fun l => ((M) l).allowed) extra) k) ?_ ?_
  · apply sum_le_sum
    intro j _
    exact (all_collected (keys k).m (keys k).t (one (keys k) header j)
      (keys k).oth (adv k) q (2^40) w.cap).le.trans (header_at h (keys k) j _)
  · rw [Reweighted.group]
    exact extra_total w hw (keys k).m
#print axioms header_forecast
end
end Short2755.Primary.RootGame.Alias29.External

-- rss41004
