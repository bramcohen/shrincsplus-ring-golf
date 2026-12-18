/-
Class 8 at the endpoint dates with the sharp count where it is proved and the
crude count elsewhere (danieljperry-c1, D1 endpoints).

`endCount j n` is greimela-73's `Wide.shapeCount` (CH27, proved for span 11 and
sizes through 79 by `Wide.shapeBound`) when `j ≤ 34` and `n ≤ 77`, and the crude
`h ^ m` of `EndClassEight.crudeCount` otherwise.  `classEightPriceEnd` prices
class 8 at every endpoint date `26 ≤ j < 44` against that count, so it replaces
`Full.classEightPrice` and `Full.classEightPriceWide`; on `j ≤ 34, n ≤ 77` its
bill is literally the bill of greimela-73's `Full.classEightPriceSharp`
(`endBill_sharp`), and on the rest it is the crude bill (`endBill_crude`).

What the swap does to the class-8 ledger (j = 26..34, loads 29..77, all three
widths, 654 cells, moments and targets from the same archive as
`Uniform2754HighEndpointPriceBound.py`, prices in ticks of 2^-20 μG scaled by
1025·1024 as the ledger is):

* booked class-8 ticks                         3,021,822
* bill with the crude count  h^m               8.56 × 10^15
* bill with the sharp count  (this file)       4.392 × 10^8

The sharp count is exactly the review's `coeff 0 m`, so the count is no longer
the gap.  The remaining factor of about 145 comes from `degree 11 m = m - 2` for
`m ≥ 12` (`trim`): `wideBillOn` charges size `m` at mass `M (m-2)`, where the
review charges `M m`.  With `degree = m` and the same sharp count the bill is
1.34 × 10^6 ticks, under the booking.  So class 8 at the endpoints still does
not close through `priceOn`; the obstruction is the trimmed degree, not the
template count.

No `sorry`.
-/
import Uniform2754HighEndpointClassEight
import Uniform2754WorkerClassEightWideBridge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount

open Cover Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical

noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

namespace EndClassEight

/-- Sharp count on `j ≤ 34, n ≤ 77`, crude count elsewhere. -/
def endCount (j n : ℕ) (h m : ℕ) : ℕ :=
  if j ≤ 34 ∧ n ≤ 77 then Wide.shapeCount m else h ^ m

theorem endCovers {n j : ℕ} (hj : j < 44) :
    ∀ m ∈ sizes n (Full.spanAt j) 8,
      (templates (Full.spanAt j) m).card ≤ endCount j n (Full.spanAt j) m := by
  intro m hm
  unfold endCount
  split_ifs with hs
  · have h11 : Full.spanAt j = 11 := by unfold Full.spanAt; omega
    rw [h11] at hm ⊢
    have := (mem_Icc.mp (mem_filter.mp hm).1).2
    exact Wide.shapeBound m (by omega)
  · exact crudeCount _ m

end EndClassEight

namespace Full
open Return.OrbitBill
variable {I : Type}

/-- **Class 8 at every endpoint date**, sharp where proved, crude elsewhere. -/
theorem classEightPriceEnd {k : Fin 3} {n j : ℕ}
    (lo : 26 ≤ j) (hi : j < 44)
    (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
    (cover : ∀ x b, prior k j x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d)
    (nn : ∀ d ≤ n, 0 ≤ M d) :
    occurrenceCost (completeClass j (spanAt j) (spanFits lo hi).2.1 8) k n
      ≤ wideBillOn (EndClassEight.endCount j n) n j (spanAt j) 8 M :=
  priceOn (EndClassEight.endCount j n) (by omega) (spanFits lo hi).1
    (spanFits lo hi).2.1 (spanFits lo hi).2.2 8
    (EndClassEight.endCovers hi) s v cover M upper nn

theorem endBill_sharp {n j : ℕ} (hn : n ≤ 77) (hj : j ≤ 34) (M : ℕ → ℚ) :
    wideBillOn (EndClassEight.endCount j n) n j (spanAt j) 8 M
      = wideBillOn (fun _ m => Wide.shapeCount m) n j (spanAt j) 8 M := by
  unfold wideBillOn EndClassEight.endCount
  simp only [if_pos (And.intro hj hn)]

theorem endBill_crude {n j : ℕ} (h : ¬ (j ≤ 34 ∧ n ≤ 77)) (M : ℕ → ℚ) :
    wideBillOn (EndClassEight.endCount j n) n j (spanAt j) 8 M
      = wideBillOn (fun h m => h ^ m) n j (spanAt j) 8 M := by
  unfold wideBillOn EndClassEight.endCount
  simp only [if_neg h]

end Full

#print axioms EndClassEight.endCovers
#print axioms Full.classEightPriceEnd
#print axioms Full.endBill_sharp
#print axioms Full.endBill_crude

end

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
