import Alias29PinNested
import Uniform2754HighSourceEncodedSparseBook
import Uniform2754HighSourceOrbitNoReverse
import Uniform2754HighSourceRollingMenu
import Uniform2754HighSourceRollingShortPhysical
import Uniform2754OrdinaryHistoryProbeRimAverage
import Uniform2754HighSourceEncodedArchive
import Uniform2754HighSourceOrbitProducer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Rolling
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 19000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (R : ∀ y,J → Part k i y n)

theorem rowsSelected {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (cover : ∀ y,totalCover k i hn hi y (fixedCut k i hi y) (R y)) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ j,score (R y j).u (R y j).p (R y j).grid) := by
  apply le_trans (physicalThree k i hn hi hh lo)
  exact mul_le_mul_of_nonneg_left
    (avgMono fun y => groupScore k i hn hi y _ (R y) early (cover y)) (Load.capPos k)

structure Replay {y : Ticket} (P : Part k i y n) where
  ledger : Rolling.Ledger
  choice : ledger=sparseTuned ∨ ledger=tuned
  ok : P.u.grant.ok
  moves : List Rolling.Step
  degree : ℕ
  small : degree≤78
  col : ℕ
  grid : P.grid=Joint.packed (Rolling.project (Rolling.run moves (prices ledger)) degree col)

def archiveScore {y : Ticket} (P : Part k i y n) (M : Replay k i P) :=
  score P.u P.p (Joint.packed (Rolling.project (Rolling.run M.moves (Rolling.seed (Rolling.limit Rolling.archive))) M.degree M.col))

theorem selectedArchive {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (cover : ∀ y,totalCover k i hn hi y (fixedCut k i hi y) (R y))
    (M : ∀ y j,Replay k i (R y j)) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ j,archiveScore k i (R y j) (M y j)) := by
  refine (rowsSelected k i hn hi R hh lo early cover).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro y
  apply sum_le_sum
  intro j _
  rw [(M y j).grid]
  exact Rolling.noLoss (M y j).choice (R y j).u (M y j).ok (R y j).p (R y j).nn
    (M y j).moves (M y j).small (M y j).col

theorem invoicedArchive {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (P : ∀ y,Producer k i hn hi y (R y))
    (M : ∀ y j,Replay k i (R y j)) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ j,archiveScore k i (R y j) (M y j)) :=
  selectedArchive k i hn hi R hh lo early
    (fun y => producerCover k i hn hi y (R y) (P y)) M
#print axioms invoicedArchive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
