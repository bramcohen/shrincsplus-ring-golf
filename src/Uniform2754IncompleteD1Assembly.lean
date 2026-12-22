import Uniform2754IncompleteStartTable
import Uniform2754IncompleteSideKey
import Uniform2754IncompleteSideKeyMono
import Uniform2754IncompleteSideZero
import Uniform2754IncompleteAreaArcs
import Uniform2754IncompletePrefixTraceBudget
import Uniform2754IncompleteD1Cells

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1
variable {t : ℕ}

/-- Each reachable count uses a checked scalar key. -/
def PrimaryInput (A : Row t) (m q L c : ℕ) :=
  Layout.Backward.maxTravel m q L < 2048-L ∨
  ∃ a : _root_.Uniform2754.SideEval.Key m L (Secondary.height t L) c,
    A.primary L c = a.primary

/-- One check per level, with the height fixed by the date and length. -/
def ForestInput (A : Row t) (m q L : ℕ) :=
  ∀ c, 2 ≤ c → c ≤ q →
    ((∃ b, (Forest.group q t L c b).Nonempty) → PrimaryInput A m q L c) ∧
    (A.forest L c).length = Secondary.height t L ∧
    ∀ i : Fin (A.forest L c).length, MarkerChecks q t L c (i.val+1) ((A.forest L c).get i)

def AreaInput (A : Row t) (m q L h : ℕ) :=
  (t+11+h < 46 → ResidualCheck q (t+11) h ((L:ℤ)*size h).toNat) ∧
  ∃ v : Tilt q t h L, ∀ r ≤ q, Required (A.tilt L) r →
    ∃ x cap : ℚ, 0 < x ∧
      Layout.Backward.UnitCheck m L (A.tiltPrice L)
        (Layout.spotBonus (L:=L) exactFollow v A.roots r (A.tiltPrice L) x) cap ∧
      Layout.areaScale (L:=L) v A.roots r (A.tiltPrice L) x * cap ≤
        (A.area L : ℚ) * ((A.tilt L).marks r : ℚ) * x^r

theorem start {t m q L : ℕ} {A : Row t} (hl : 1 ≤ L) (roots : A.roots = Terminal.grid)
    (forest : A.explicitForest L = true → ForestInput A m q L)
    (area : A.explicitForest L = false → AreaInput A m q L (Secondary.height t L)) :
    StartTable A m q L where
  explicit e c lo hi := by
    obtain ⟨key,len,markers⟩ := forest e c lo hi
    refine ⟨fun ne => ?_,len,markers⟩
    rcases key ne with short | ⟨a,eq⟩
    · exact Layout.Backward.emptyChoice _ _ _ _ _ _ hl short
    rw [eq]
    exact Layout.Backward.keyChoice a q
  area e := by
    obtain ⟨res,v,terms⟩ := area e
    apply Layout.Backward.areaEntries hl res v
    intro r hr req
    refine ⟨?_,terms r hr req⟩
    rw [roots]
    exact requiredZero req

structure Inputs (D : GapData) : Prop where
  grid : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
    (D j k i).roots = Terminal.grid ∧ (D j k i).rho = Terminal.repairPrice
  traces : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
    Layout.TraceBudget j k (i.val+1) (D j k i).moment
  lengths : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
    ∀ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
      ∃ m ≤ Layout.minAge k (j.val+1),
        ((D j k i).explicitForest (s+1) = true → ForestInput (D j k i) m (i.val+1) (s+1)) ∧
        ((D j k i).explicitForest (s+1) = false → AreaInput (D j k i) m (i.val+1) (s+1)
          (Secondary.height (j.val+1) (s+1)))
  row : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
    Load.commonPrice k i * incompleteQuote D j k i * 10^6 ≤ (_root_.Uniform2754.D1.cells i j k : ℚ) / 10^8

theorem bound {D : GapData}
    (a : Inputs D) : totalCost gapRows ≤ 50813 / 100 := by
  have paid : Paid D := by
    apply paidOfStarts a.grid (fun j hj k i lo => (a.traces j hj k i lo).stored (Nat.succ_pos i.val))
    intro j hj k i lo s hs
    obtain ⟨m,le,forest,area⟩ := a.lengths j hj k i lo s hs
    exact ⟨m,le,start (Nat.succ_pos s) (a.grid j hj k i lo).1 forest area⟩
  apply budget paid
  refine _root_.Uniform2754.D1.totalCells
    (fun i j k => Load.commonPrice k i * served (incompleteQuote D) j k i) ?_
  intro i j k
  unfold served
  split
  · rename_i h
    exact a.row i j k h.1 h.2
  rw [mul_zero,zero_mul]
  positivity

#print axioms start
#print axioms bound
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
