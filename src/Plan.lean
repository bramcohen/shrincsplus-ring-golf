import Partial
import Suffix
namespace Short2755.Primary.EndPairs
open Windows Credit Pooled Exit Continuation Coverage Flex
set_option exponentiation.threshold 100000
set_option maxHeartbeats 150000000
set_option maxRecDepth 100000

-- Targets only. No floating input is trusted by the reserve theorem.
structure Costs where
  diag : ℚ
  sibling : ℚ
  cousins : ℚ
  branches : ℚ
def goal (w : Row) : Costs := match w.cap with
  | 1024 => ⟨2252/100000, 32/100000, 77/100000, 40/100000⟩
  | 611382492 => ⟨2252/100000, 32/100000, 77/100000, 40/100000⟩
  | 2056437386 => ⟨2254/100000, 32/100000, 77/100000, 40/100000⟩
  | 5333738689 => ⟨2259/100000, 32/100000, 77/100000, 40/100000⟩
  | 12148001999 => ⟨2268/100000, 33/100000, 78/100000, 40/100000⟩
  | 23265933138 => ⟨2282/100000, 33/100000, 78/100000, 40/100000⟩
  | 39128479546 => ⟨2304/100000, 33/100000, 79/100000, 41/100000⟩
  | 55336026449 => ⟨2326/100000, 33/100000, 79/100000, 41/100000⟩
  | 71761947897 => ⟨2349/100000, 34/100000, 80/100000, 42/100000⟩
  | _ => ⟨0,0,0,0⟩
def Costs.total (x : Costs) := x.diag + x.sibling + x.cousins + x.branches
def room (w : Row) := left w - twoCost w - (goal w).total * (part true w).m
theorem reserveAll (w : Row) (hw : w ∈ tightTable) :
    (3/1000)*(part true w).m ≤ room w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

structure Ledger (w : Row) (r : Raw) (x : Costs) (rest : ℚ) : Prop where
  mean : (r.norm 0).m ≤ (part false w).m + measured w + extra w
  high : (r.norm 0).u ≤ (Flex.t w).u
  fire : (r.norm 0).f ≤ (Flex.t w).f
  heavy : 0 ≤ (r.norm 0).h ∧ (r.norm 0).h ≤ (r.norm 0).m
  lower : (r.norm 0).h ≤ payAll r
  accounting : payAll r ≤ inactive w + MorePairs.charge w/(4*d .equal) +
    twoCost w + x.total + rest
  diag : x.diag ≤ (goal w).diag * (part true w).m
  sibling : x.sibling ≤ (goal w).sibling * (part true w).m
  cousins : x.cousins ≤ (goal w).cousins * (part true w).m
  branches : x.branches ≤ (goal w).branches * (part true w).m
  remainder : rest ≤ room w

theorem toPending {w : Row} {r : Raw} {x : Costs} {rest : ℚ}
    (h : Ledger w r x rest) : Flex.Pending w r := by
  refine ⟨h.mean,h.high,h.fire,h.heavy,h.lower,?_⟩
  have a := h.accounting
  have b := h.remainder
  unfold pathLeft
  unfold room at b
  unfold Costs.total at a b
  linarith only [a,b,h.diag,h.sibling,h.cousins,h.branches]
#print axioms reserveAll
#print axioms toPending
end Short2755.Primary.EndPairs
