import Uniform2754FinalSmall
import Uniform2754Draw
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
open Distinct
open Reentry Reentry.Ledger2754
open Wide.Scan2754 (Input)
def term (u : Spec) (f : Fee) (j : Place) (xs : List Answer) :=
  Wide.Scan2754.collect (one u.key f j) xs (fun _ => 0) default
theorem positive (u : Spec) (f : Fee) (h : ∀ k n a, 0 ≤ f k n a) (j : Place) (xs : List Answer) :
    0 ≤ term u f j xs :=
  Wide.Scan2754.collect_nn _ (fun _ _ => ite_nonneg (h _ _ _) le_rfl) _ _ _

theorem hit (v : Key) (f : Fee) (j : Place) (c : Place → ℕ) (H : Body c)
    (h : j ∈ v.m.allowed) : one v f j c H = f (Census.tier j) (c j) (H j) := if_pos h
theorem emptyAt (v : Key) (f : Fee) (j : Place) (c : Place → ℕ) (H : Body c)
    (h : j ∉ v.m.allowed) : one v f j c H = 0 := if_neg h
theorem splitAt (u : Spec) (j : Place) (xs : List Answer) :
    2^127*score u xs j ≤ Draw2754.ratio * term u actualLaw.score j xs +
    Draw2754.ratio * term u largeLaw.score j xs + term u Draw2754.header j xs := by
  rw [price_batch]
  unfold term
  suffices h1 : ∀ c (H : Body c),
      2^127*Wide.Scan2754.collect (fun _ b => odds u.m*u.m.law.wt j*share (Census.tier j) (b j)) xs c H ≤
      Draw2754.ratio * Wide.Scan2754.collect (one u.key actualLaw.score j) xs c H +
      Draw2754.ratio * Wide.Scan2754.collect (one u.key largeLaw.score j) xs c H +
      Wide.Scan2754.collect (one u.key Draw2754.header j) xs c H from h1 _ _
  intro c H
  induction xs generalizing c with
  | nil =>
    simp only [Wide.Scan2754.collect]
    by_cases hj : j ∈ u.m.allowed
    · rw [hit u.key _ _ _ _ hj, hit u.key _ _ _ _ hj, hit u.key _ _ _ _ hj]
      rw [←mul_assoc,←mul_assoc]
      refine (mul_le_mul_of_nonneg_right (Draw2754.pay_cap _ _ hj) (share_nn _ _)).trans
        ((Draw2754.price_partition _ _ _).trans ?_)
      rw [←mul_add,Draw2754.header,←mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add (rangeCover _ _ _).le le_rfl) Draw2754.ratio_pos.le
    · rw [emptyAt u.key _ _ _ _ hj, emptyAt u.key _ _ _ _ hj, emptyAt u.key _ _ _ _ hj]
      have z : u.m.law.wt j = 0 := dead u.key j hj
      simp [z]
  | cons _ _ ih => simp only [Wide.Scan2754.collect];exact ih _ _
#print axioms splitAt
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
