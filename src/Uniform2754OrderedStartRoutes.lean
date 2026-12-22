import Uniform2754OrderedStartGeometry
import Uniform2754CompleteForced
import Uniform2754ChainOrderedProofNear
import Uniform2754ChainOrderedProofLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Direct Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Start

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Reentry.Uniform2754.HighSource.LateCount.Full (regions)
open Cover
open Reentry.Paired

/-- Retain the original prefix region while pinning the suffix ticket. -/
def pinnedCost {k : Fin 3} {n j : ℕ} (hn : 0 < n) (hj : j < 44)
    (g : List Tile) (h : g.length ≤ n) (d : ℕ) (x : Ticket) :=
  (n.descFactorial g.length : ℚ) *
    ∑ H ∈ regions k hn hj x, probability (fun B =>
      B ∈ Fintype.piFinset (populationBatch (LateCount.Full.representative k hn hj x H) (fixedMarks g h))
        ∧ HighSource.suffix k n (force j d (len (generation g) d) x) j B)

def routeQuote (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44) (g : List Tile) :=
  if h : g.length ≤ n then
    ∑ d ∈ range (generation g+1),
      avg (pinnedCost (k:=k) hn hj g h d) / 2^len (generation g) d
  else 0

theorem draw_le_routeQuote {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}
    (hn : 0 < n) (hj : j < 26) (small : m.val < 8)
    (mem : g ∈ filtered k n j m) :
    avg (drawPrice k n j g) ≤ routeQuote k hn (by omega : j < 44) g := by
  have high : j < 44 := by omega
  have gen := (nearSlot (j:=⟨j,high⟩) mem small).2.1
  have endAt : j+1+generation g ≤ 46 := by omega
  rw [← stopped_eq _ _ _ endAt,stopped,routeQuote]
  by_cases fit : g.length ≤ n
  · rw [dif_pos fit]
    apply sum_le_sum
    intro d _
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact avgMono fun x => forcedRegions fit hn high (mem_filter.mp mem).2.1 x d _
  simp [fit, drawPrice, avgConst]

def filteredBill (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44) (m : Fin 9) :=
  Load.unitCap k * ∑ g ∈ filtered k n j m, routeQuote k hn hj g

theorem filteredBound {k : Fin 3} {n j : ℕ} {m : Fin 9}
    (hn : 0 < n) (hj : j < 26) (small : m.val < 8) :
    piece k n j m ≤ filteredBill k hn (by omega : j < 44) m := by
  refine (filteredPrice (by omega : j < 44) m (.inl small)).trans ?_
  unfold filteredBill
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  conv_lhs => unfold avg; rw [sum_comm,sum_div]
  exact sum_le_sum fun g hg => draw_le_routeQuote hn hj small hg

#print axioms filteredBound

def paid (k : Fin 3) (n j : ℕ) (m : Fin 9) (q : ℚ) :=
  commonPrice k n * q ≤
    (_root_.Uniform2754.PriceBridge.Deep.Start.ticks k n j m : ℚ) / 2^20

/-- Class eight allows repeated owners. The other classes may use a
direct charge or the filtered sum of pinned regions. -/
theorem combine
    (routes : ∀ (k : Fin 3) (n : ℕ) (a : Active k n) (j : ℕ) (hj : j < 26)
      (m : Fin 9), m.val < 8 → ¬tooShort k n j m →
      paid k n j m (piece k n j m) ∨
      paid k n j m (filteredBill k (by have := a.1; omega : 0 < n) (by omega : j < 44) m))
    (tail : ∀ (k : Fin 3) (n : ℕ), Active k n → ∀ j, j < 26 →
      2^Return.floor k j < n → paid k n j 8 (piece k n j 8)) :
    StartBound startAllowance piece := by
  apply fromRemaining
  intro k n a j hj m needed
  by_cases small : m.val < 8
  · rcases routes k n a j hj m small needed with direct|bill
    · exact direct
    exact le_trans (mul_le_mul_of_nonneg_left
      (filteredBound (by have := a.1; omega : 0 < n) hj small)
      (by unfold commonPrice Load.common; positivity)) bill
  have eq : m = 8 := Fin.ext (by change m.val = 8; omega)
  subst m
  exact tail k n a j hj (lt_of_not_ge fun bad => needed (.inl bad))

#print axioms combine

end Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
