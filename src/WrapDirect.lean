import WrapGrid
import TrioBridgeTransfer
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
attribute [local instance] records prefixes
attribute [local irreducible] edge Joint.read wire lowPos lastBit roll token
variable (i : Fin 31) (x : Phys)
def ceiling (v : Helpers i) (n : ℕ) :=
  umean (Matrix (load i)) (fun R => rising (gridCost i x v R) n)
theorem ceilingNN (v : Helpers i) (n : ℕ) : 0 ≤ ceiling i x v n :=
  umean_nonneg fun R => (gridNN i x v R n).trans (above _ n)
theorem ceilingInc (v : Helpers i) : Monotone (ceiling i x v) :=
  fun _ _ h => umean_mono fun _ => inc _ h
def curve (n j : ℕ) :=
  RootIndividual.best (Cert.exactMean n) (Trio.rho^j*(Trio.base i*FullGuard.second n))
theorem onePrefix (hi : layer i = 0) (v B : Helpers i) (h : inside x v B) :
    price i x (curve i) (describe i x B) ≤ ceiling i x v (occupancy i B (dest i x)) := by
  rw [price,←realized i x (curve i) hi B]
  apply max_le (ceilingNN _ _ _ _)
  have e : value i x (curve i) B = umean (Matrix (load i)) (fun R => FullGuard.payment i B R x) := by
    simp_rw [FullGuard.same]
    exact (columnDP _ _ _ ordered.1 _).symm
  rw [e]
  exact umean_mono fun R => (gridCover i x v R hi B h).trans (above _ _)

def prefixCost (se : Trio.exceptional x) (v : Helpers i) :=
  (∏ j, rolled x (v j) 42) *
    totalCost univ (fun j => bern (occupancyRate (timeLeft x (atSeam x se) (v j)))) (ceiling i x v)
def directCost (se : Trio.exceptional x) := ∑ r : Prefix i x, prefixCost i x se (rep i x r)

theorem directCap (hi : layer i = 0) (se : Trio.exceptional x) :
    FullGuard.tracePrice i x ≤ directCost i x se := by
  unfold FullGuard.tracePrice exactBill directCost
  rw [←pushforward]
  apply le_trans _ (sum_le_sum (s:=univ) (fun r _ =>
    wrapPaid x i hi se (rep i x r) _ (ceilingNN i x _) (ceilingInc i x _)))
  rw [←umean_sum]
  apply umean_mono
  intro B
  simp only [member]
  rw [sum_eq_single (label i x B)]
  · rw [if_pos rfl]
    exact onePrefix i x hi _ B ((member i x B _).mpr rfl)
  · intro r _ ne
    exact if_neg (Ne.symm ne)
  · simp

theorem finalInputs
    (u : SiblingTotals 6 31122398 6047846323)
    (v : SiblingTotals 7 56690458 10687364659)
    (w : SiblingTotals 8 101305099 18520534825)
    (a : Window.earlyGoal 6) (b : Window.earlyGoal 7) (c : Window.earlyGoal 8) :
    FullGuard.JointInputs :=
  jointInputs (totalsCap 6 (by decide) (by decide) u)
    (totalsCap 7 (by decide) (by decide) v) (totalsCap 8 (by decide) (by decide) w)
    (Window.estimateEarly 6 (by decide) (by decide) a)
    (Window.estimateEarly 7 (by decide) (by decide) b)
    (Window.estimateEarly 8 (by decide) (by decide) c)
#print axioms directCap
#print axioms finalInputs
end
end Short2755.Primary.Trio.Track.Both
