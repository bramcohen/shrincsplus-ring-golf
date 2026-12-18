import Flex
import Power
namespace Short2755.Primary.Flex
open Windows Credit Pooled Exit Continuation Coverage
set_option exponentiation.threshold 100000
set_option maxHeartbeats 150000000
set_option maxRecDepth 100000
def twoRows : List (ℕ × ℕ × ℕ) := [
  (10,429823994262420615,0),
  (11,1102846754241343305,0),
  (12,2667270185827962619,0),
  (13,6136860241634515052,0),
  (14,13527967520376702578,0),
  (15,28731459751868189343,4481602762199885540),
  (16,59058418652105655165,9042381438990071075),
  (17,117924699234968355492,17739066480364567431),
  (18,229425936446504852546,33934341435582155356),
  (19,435999937320584087912,63453928010667664852),
  (20,811048130620377357365,116218305685303598190),
  (21,1479463714623052175571,208855724025970512850),
  (22,2650568679312455828324,368840065081431576347),
  (23,4670432960322579370051,640969175589073502444),
  (24,8104077579074112702823,1097392294237360768646),
  (25,13862913774894525768690,1852962456975948112481),
  (26,23400516614223302864365,3088544960049224189930),
  (27,39011451073368226506630,5086087438648248937416)]

def twoCost (w : Row) : ℚ :=
  ((splitWeights w).zipWith (fun v r =>
    v.1 * relative 0 r.1 r.2.1 + v.2 * relative 1 r.1 r.2.2) twoRows).sum / 10^12
def measured (w : Row) := Headroom.priced w + Headroom.added w + Headroom.topCost w + twoCost w
def extra (w : Row) := ratio*(part true w).m - measured w
def pathLeft (w : Row) := left w - Headroom.topCost w - twoCost w

theorem orderTwo : twoRows.map Prod.fst = Headroom.extras.map Prod.fst := by decide +kernel
theorem reserve (w : Row) (hw : w ∈ tightTable) :
    (103/1000)*(part true w).m ≤ extra w ∧
    (25/1000)*(part true w).m ≤ pathLeft w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

-- A new mass can always pay its uncut cost in the path diagonal.
-- The cross products it creates are a separate obligation.
theorem fullIncrement {x y : ℚ} (hy : 0 ≤ y) :
    Shared.price (x+y) ≤ Shared.price x + y := by
  have h : Shared.clip x ≤ x+y := (min_le_left _ _).trans (le_add_of_nonneg_right hy)
  apply (Shared.optimal h).trans
  unfold Shared.price
  linarith

structure Pending (w : Row) (r : Raw) : Prop where
  mean : (r.norm 0).m ≤ (part false w).m + measured w + extra w
  high : (r.norm 0).u ≤ (t w).u
  fire : (r.norm 0).f ≤ (t w).f
  heavy : 0 ≤ (r.norm 0).h ∧ (r.norm 0).h ≤ (r.norm 0).m
  lower : (r.norm 0).h ≤ payAll r
  combined : payAll r ≤ inactive w + MorePairs.charge w/(4*d .equal) +
    Headroom.topCost w + twoCost w + pathLeft w
theorem bridge {w : Row} {r : Raw} (h : Pending w r) : Bounds w r := by
  refine ⟨?_,h.high,h.fire,h.heavy,h.lower,?_⟩
  · have m := h.mean
    unfold extra at m
    linarith only [m]
  · have c := h.combined
    unfold pathLeft left at c
    unfold budget
    linarith only [c]

theorem combine (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (raw : Row → Raw) (inputs : ∀ w ∈ tightTable, Pending w (raw w))
    (rates : ∀ w (_hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      Ready w (raw w) → ∀ data, momentsOK data w →
      ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
        t ≤ tier*(q*tape131 .equal w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * (limit .equal/2^127) := by
  exact close q low high p raw (fun w hw => bridge (inputs w hw)) rates
#print axioms fullIncrement
#print axioms reserve
#print axioms combine
end Short2755.Primary.Flex
