import RootIntegrationFallback
import RootIntegrationBill
import RootIntegrationActual
import RootPrefixPrice
import RootLowTail
import High
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Combined
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure
open Terminal
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

variable (i : Fin 31)

def routeMean := umean (Fin (load i) → Rank.Path) (Rank.mass i)
def routePrice := umean (Fin (load i) → Rank.Path) (Rank.bill i)
def cutPrice := umean (Fin (load i) → Front) (Sixteen.charge16 i) + Rare.cost i 17
def cutMean := umean (Fin (load i) → Front) (Sixteen.mass i) + Rare.cost i 17

theorem byRoute :
    umean (Hist i) (obs i) = routeMean i ∧
    umean (Hist i) (fun H => price (obs i H)) ≤ routePrice i := by
  constructor
  · exact (Rank.byRoute i id).trans (umean_congr fun v => Rank.routeMean i v)
  · exact (Rank.byRoute i price).le.trans (umean_mono fun v => Rank.localPrice i v)

theorem byCut :
    umean (Hist i) (obs i) ≤ cutMean i ∧
    umean (Hist i) (fun H => price (obs i H)) ≤ cutPrice i := by
  constructor
  · apply (Rare.reduce id (fun _ _ _ => le_rfl) i (Rare.allCaps i) 17).trans
    apply add_le_add _ le_rfl
    rw [←umean_equiv (split i).unpack.symm,umean_prod]
    exact umean_mono (fun b => (Sixteen.atMean i b).le)
  · apply (Rare.reduce price (fun _ _ h => Flex.fullIncrement h) i (Rare.allCaps i) 17).trans
    apply add_le_add _ le_rfl
    rw [←umean_equiv (split i).unpack.symm,umean_prod]
    exact umean_mono (fun b => Sixteen.atCost i b)

structure Plan where
  action : ∀ i, LowTail.Strategy i
  stop : ∀ i, LowTail.Policy i

def limit (p : Plan) :=
  min (umean (Fin (load i) → Front) (CertifiedGuard.bill i))
    (min (routePrice i) (min (cutPrice i) (LowTail.hybrid i (p.action i) (p.stop i))))
def weighted (w : Row) (v : Fin 31 → ℚ) := ∑ j, Cells.weight w j * v j

theorem compare (w : Row) (p : Plan) :
    total w id ≤ weighted w (fun j => min (routeMean j) (cutMean j)) ∧
    total w price ≤ weighted w (fun j => limit j p) := by
  constructor
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (le_min (byRoute j).1.le (byCut j).1) (Cells.nonneg w j)
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (le_min (CertifiedGuard.row j) (le_min (byRoute j).2 (le_min (byCut j).2
        (LowTail.hybridBound j (p.action j) (p.stop j))))) (Cells.nonneg w j)

theorem accepted (w : Row) (p : Plan) :
    RootInput.ledger w id ≤ weighted w (fun j => min (routeMean j) (cutMean j)) ∧
    RootInput.ledger w price ≤ weighted w (fun j => limit j p) := by
  rw [RootInput.transfer,RootInput.transfer]
  exact compare w p

structure Outside where
  xs : List Background
  high : ℚ
  fire : ℚ

structure Valid (w : Row) (v : Outside) : Prop where
  mean : _root_.Short2755.Primary.Grid.Join.Measure.A v.xs ≤ (part false w).m
  heavy : _root_.Short2755.Primary.Grid.Join.Measure.B v.xs ≤ (part false w).h
  diag : _root_.Short2755.Primary.Grid.Join.Measure.C v.xs / (4*d .equal) ≤ (part false w).l
  cross : _root_.Short2755.Primary.Grid.Join.Measure.E v.xs ≤ (part false w).v
  highLimit : v.high ≤ Cap.U w
  fireLimit : v.fire ≤ Cap.F w

def back (v : Outside) := background v.xs v.high v.fire

theorem finish (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (prob : ℚ)
    (xs : Row → Outside) (outside : ∀ w ∈ tightTable, Valid w (xs w)) (p : Row → Plan) (z : Row → ℚ)
    (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (m : ∀ w ∈ tightTable, weighted w (fun j => min (routeMean j) (cutMean j)) + z w ≤
      Flex.ratio * (part true w).m)
    (c : ∀ w ∈ tightTable, weighted w (fun j => limit j (p w)) + z w ≤ Flex.active w)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      RateAudit.Evidence q prob w (raw w (back (xs w)) (z w))) :
    prob ≤ q * (Flex.tighter/2^127) := by
  refine Ledger.close q low high prob (fun w => back (xs w)) z ?_ pos ?_ ?_ game
  · intro w hw
    exact Cap.actual hw _ _ _ (outside w hw).mean (outside w hw).heavy (outside w hw).diag (outside w hw).cross
      (outside w hw).highLimit (outside w hw).fireLimit
  · exact fun w hw => (add_le_add (compare w (p w)).1 le_rfl).trans (m w hw)
  · exact fun w hw => (add_le_add (compare w (p w)).2 le_rfl).trans (c w hw)
#print axioms accepted
#print axioms finish
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Combined
