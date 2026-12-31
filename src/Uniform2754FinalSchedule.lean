import Uniform2754FinalSmall
import Uniform2754FinalFixedRow
import Uniform2754FinalFixedCost
import Uniform2754FinalPostedCap
import Uniform2754FinalPoint
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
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
variable {room : ℚ} (fit : Fits room) (ok : 0 ≤ room+Draw2754.gain)
    (q : ℕ) (lo : 1 ≤ q) (hi : q ≤ 2^127)

def quote {Msg : Type} [DecidableEq Msg] (g : Game Answer) (a : Adv Salt Msg Answer)
    (L : ℕ) (row : Row) :=
  (sample g a q L row).law.ev (Stopped.charge g a q L row)

include fit ok lo hi in
theorem strongSchedule :
    ∃ L w, Stopped.permitted q L ∧
      ∀ {Msg : Type} [Fintype Msg] [DecidableEq Msg] (v : Spec) (a : Adv Salt Msg Answer),
        quote q v.game a L w ≤ allowanceAt q := by
  by_cases large : 380688 ≤ q
  · obtain ⟨z,hz,l,h⟩ : ∃ z ∈ tightTable, (z.lo ≤ q ∨ z = tightG) ∧ q ≤ z.hi := by
      by_cases short : q ≤ tightG.hi
      · exact ⟨tightG,by simp [tightTable],.inr rfl,short⟩
      obtain ⟨z,hz,l,h⟩ := tightCovered q
        ((show 761376 ≤ tightG.hi by decide +kernel).trans (Nat.lt_of_not_ge short).le) hi
      exact ⟨z,hz,.inl l,h⟩
    obtain ⟨r,hr⟩ := AllRows.coverage z hz
    refine ⟨2^40,z,.inl rfl,?_⟩
    intro Msg _ _ v a
    exact singleRow q z fit ok hr large l hz h v a
  · refine ⟨q,Sm.w,.inr ⟨rfl, by omega⟩,?_⟩
    intro Msg _ _ v a
    have m := short_price oneKey (fun _ => v.key) q lo (by omega)
      (short_mean fit ok oneKey (fun _ => v.key))
    unfold Sm.avg at m
    rw [RootGame.const] at m
    exact (postedShortRaw v a q (by omega)).trans m

include fit ok lo hi in
theorem weakSchedule :
    ∃ w, ∀ {Msg : Type} [Fintype Msg] [DecidableEq Msg] {f : Failures}
      (h : usable f) (v : Input) (a : Adv Salt Msg Answer) (n : ℕ), n ≤ 2^41 →
      quote q (Wide.Scan2754.game (Wide.data h) v) a (2^40) w +
        (1-(Wide.Scan2754.tries h v.t)^n) ≤ 3*allowanceAt q := by
  obtain ⟨w,small,large,size⟩ : ∃ w : Row, (q ≤ 2^48 → w.cap = 8) ∧
      (q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q ∧ q ≤ w.hi) ∧ 2^40+w.cap ≤ Weak.Nmax := by
    by_cases h : q ≤ 2^48
    · exact ⟨Sm.w, fun _ => rfl, fun _ => by omega, by decide +kernel⟩
    obtain ⟨z,hz,l,r⟩ := tightCovered q (by omega) hi
    have := (PrefixMean.numeric z hz).1
    exact ⟨z,fun _ => by omega,fun _ => ⟨hz,l,r⟩,by unfold Weak.Nmax;omega⟩
  refine ⟨w,?_⟩
  intro Msg _ _ f h v a n hn
  refine le_trans (add_le_add (Wide.Scan2754.fixedCost (Wide.data h) v a q w ?_) le_rfl)
    (weak_total _ (clean fit ok) size
      (early_limit _ (clean fit ok) q lo w (fun b => ⟨(large b).1,(large b).2.1⟩))
      (retry_limit lo (Wide.Scan2754.once h v.t) hn))
  by_cases b : q ≤ 2^48
  · rw [earlyCharge,if_pos b]
    exact Wide.Scan2754.short _ _ _ _ _ (small b) b
  · obtain ⟨hw,_,up⟩ := large (by omega)
    exact Wide.Scan2754.reg _ _ _ _ _ hw (by omega) up
#print axioms strongSchedule
#print axioms weakSchedule
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
