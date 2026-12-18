import TrioWindowTransfer
import SiblingWrap
import ProgramPrice
namespace Short2755.Primary.Trio.Track
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
attribute [local instance] records population
attribute [local irreducible] edge Joint.read wire lowPos lastBit roll truncated token priceOne FullGuard.second

variable (i : Fin 31) (x : Phys)
def siblingTerm (w : Witness i x) :=
  umean (Matrix (load i)) (fullScore i FullGuard.keep x (replay i x w))

def ordinaryBill (seven : Bool) :=
  ∑ a : attainable i x, max 0 (siblingTerm i x ((labels i x).symm a)) *
    ∏ j, priceOne x (source ((labels i x).symm a j)) seven

theorem ordinaryBound (seven : Bool) (h : ordinaryTarget x seven) :
    siblingBill i x ≤ ordinaryBill i x seven := by
  unfold ordinaryBill siblingBill
  rw [←Equiv.sum_comp (labels i x)]
  simp only [Equiv.symm_apply_apply]
  apply sum_le_sum
  intro w _
  apply le_trans (mul_le_mul_of_nonneg_right (le_max_right (0:ℚ) (siblingTerm i x w))
    (prod_nonneg (s:=univ) (f:=fun j => law (w j)) (fun _ _ => lawNN _)))
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => lawNN _) (fun _ _ => recorded x seven h _))
    (le_max_left _ _)

def aliasSide (x : Phys) : Bool := decide (¬Joint.internal x)

theorem regularBound (h : ¬Trio.exceptional x) :
    siblingBill i x ≤ ordinaryBill i x (aliasSide x) :=
  ordinaryBound i x _ (targets x _ h (fun t => of_decide_eq_true t))

def directBill (seven : Bool) :=
  programBill i x (fun n j => RootIndividual.best (Cert.exactMean n) (Trio.rho^j*(Trio.base i*FullGuard.second n))) seven

theorem directBound (h : ¬Trio.exceptional x) :
    FullGuard.tracePrice i x ≤ directBill i x (aliasSide x) :=
  branchPaid i x (fun n j => RootIndividual.best (Cert.exactMean n) (Trio.rho^j*(Trio.base i*FullGuard.second n))) h

structure SiblingTotals (a b : ℕ) : Prop where
  regular : ∀ x, ¬Trio.exceptional x →
    ordinaryBill i x (aliasSide x) ≤ ActiveCert.size i / 2^48 * scaledOut a
  wrap : ∀ x (h : Trio.exceptional x), Both.wrapCost i x (atSeam x h) ≤
    ActiveCert.size i / 2^48 * scaledOut b

theorem totalsCap (hi : layer i = 0) (small : load i ≤ 18) {a b : ℕ}
    (h : SiblingTotals i a b) : siblingBound i a b :=
  Both.siblingRows i hi small (fun p t => (regularBound i p t).trans (h.regular p t)) h.wrap

def pricedPrograms {a b c : ℚ} (ha : 0 ≤ a) (hac : a ≤ c) (hb : 0 ≤ b)
    (wrap : ∀ p, Trio.exceptional p → FullGuard.tracePrice i p ≤ b)
    (eight : ∀ p, ¬Trio.exceptional p → Joint.internal p → directBill i p false ≤ c)
    (seven : ∀ p, ¬Trio.exceptional p → ¬Joint.internal p → directBill i p true ≤ a) :
    FullGuard.Prices i where
  seven := a
  eight := c
  wrap := b
  nonneg := ha
  ordered := hac
  wrapNN := hb
  exception := wrap
  inside p t k := (directBound i p t).trans (by simpa [aliasSide,k] using eight p t k)
  outsideSeam p t k := (directBound i p t).trans (by simpa [aliasSide,k] using seven p t k)

theorem inputsFromTotals
    (u : SiblingTotals 6 31122398 6047846323)
    (v : SiblingTotals 7 56690458 10687364659)
    (w : SiblingTotals 8 101305099 18520534825)
    (a : TrioCross.Window.prefixGoal 6) (b : TrioCross.Window.prefixGoal 7)
    (c : TrioCross.Window.prefixGoal 8) : FullGuard.JointInputs :=
  jointInputs (totalsCap 6 (by decide) (by decide) u)
    (totalsCap 7 (by decide) (by decide) v) (totalsCap 8 (by decide) (by decide) w)
    (TrioCross.Window.estimatePrefix 6 (by decide) (by decide) a)
    (TrioCross.Window.estimatePrefix 7 (by decide) (by decide) b)
    (TrioCross.Window.estimatePrefix 8 (by decide) (by decide) c)

#print axioms totalsCap
#print axioms pricedPrograms
#print axioms inputsFromTotals
end
end Short2755.Primary.Trio.Track
