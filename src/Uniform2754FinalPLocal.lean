import Uniform2754FinalLocal
import Uniform2754FinalPSmall
import Uniform2754DrawPDraw
import Uniform2754HeaderPForecast
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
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
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct

def term {P : _root_.Alias29.U2754.DigestP.Point} (u : Spec P) (f : Fee) (j : Place) (xs : List Answer) :=
  Draw2754P.collect P (one u.key f j) xs (fun _ => 0) default
theorem positive {P : _root_.Alias29.U2754.DigestP.Point} (u : Spec P) (f : Fee)
    (h : ∀ k n a, 0 ≤ f k n a) (j : Place) (xs : List Answer) :
    0 ≤ term u f j xs :=
  Draw2754P.collect_nn P _ (fun _ _ => ite_nonneg (h _ _ _) le_rfl) _ _ _

theorem splitAt {P : _root_.Alias29.U2754.DigestP.Point} (u : Spec P) (j : Place) (xs : List Answer) :
    2^127*score u xs j ≤ Draw2754P.ratio P * term u Reentry.actualLaw.score j xs +
    Draw2754P.ratio P * term u Reentry.largeLaw.score j xs + term u (Draw2754P.header P) j xs := by
  rw [price_batch]
  unfold term
  suffices h1 : ∀ c (H : Body c),
      2^127*Draw2754P.collect P (fun _ b => _root_.Alias29.U2754.DigestP.odds P u.m*u.m.law.wt j*share (Census.tier j) (b j)) xs c H ≤
      Draw2754P.ratio P * Draw2754P.collect P (one u.key Reentry.actualLaw.score j) xs c H +
      Draw2754P.ratio P * Draw2754P.collect P (one u.key Reentry.largeLaw.score j) xs c H +
      Draw2754P.collect P (one u.key (Draw2754P.header P) j) xs c H from h1 _ _
  intro c H
  induction xs generalizing c with
  | nil =>
    simp only [Draw2754P.collect]
    by_cases hj : j ∈ u.m.allowed
    · rw [Strong2754.hit u.key _ _ _ _ hj, Strong2754.hit u.key _ _ _ _ hj, Strong2754.hit u.key _ _ _ _ hj]
      rw [←mul_assoc,←mul_assoc]
      refine (mul_le_mul_of_nonneg_right (Draw2754P.pay_cap P _ _ hj) (share_nn _ _)).trans
        ((Draw2754P.price_partition P _ _ _).trans ?_)
      rw [←mul_add,Draw2754P.header,←mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add (Reentry.rangeCover _ _ _).le le_rfl)
        (Draw2754P.ratio_pos P).le
    · rw [Strong2754.emptyAt u.key _ _ _ _ hj, Strong2754.emptyAt u.key _ _ _ _ hj,
        Strong2754.emptyAt u.key _ _ _ _ hj]
      have z : u.m.law.wt j = 0 := dead u.key j hj
      simp [z]
  | cons _ _ ih => simp only [Draw2754P.collect];exact ih _ _
#print axioms splitAt
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
