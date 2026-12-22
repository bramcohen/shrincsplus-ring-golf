import Uniform2754LightTicketPrefix
import Uniform2754LightCostBridge

/-! UNTESTED. Evaluate first transitions without scanning the 24 menu
cells for each outgoing slot. The continuation lookup selects its own
group and hit. Rows beyond the available capacity vanish. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2400000

def ticketPrice (u b q : ℕ) (p : Menu) (w : Window) :=
  sumTo (fun n =>
    costN (den u b) (16*radix b) q w.k w.x n (incomingWord u b q w)
      (fun e l s hb t => slicedWord 5 u b w.k e l s false false (decide (hb = 1))
        ⟨t % 4, Nat.mod_lt _ (by decide)⟩)
      (fun hb s hit => P q p (decide (hb = 1)) true
        (Paired.Duty.fullStep w q (w.k+n) s hit))) (q-w.k-w.x+1)

theorem ticketPrice_eq (u b q : ℕ) (p : Menu) (w : Window) :
    ticketPrice u b q p w = recordPrice u b q p w := by
  rw [ticketPrice, lightSumTo_eq, recordPrice_eq, slicedPass]
  trans ∑ n ∈ range (q-w.k-w.x+1),
    slicedCost 5 u b q w false false (incomingWord u b q w) (P q p) n
  · refine sum_congr rfl fun n _ => ?_
    exact (slicedCost_eq_costN 5 u b q w false false (incomingWord u b q w) (P q p) n).symm
  · refine sum_subset (range_mono (by omega)) fun n _ hn => ?_
    rw [mem_range] at hn
    rw [slicedCost, if_neg (show ¬ w.k+w.x+n ≤ q by omega)]

def ticketRoot (u q : ℕ) (p : Menu) :=
  sumTo (fun l => q.choose l * ((u-1)^(q-l) *
    ticketPrice u 0 q p (Paired.Duty.start (Reuse.origin l)))) (q+1)

theorem ticketRoot_eq (u q : ℕ) (p : Menu) :
    ticketRoot u q p = rootNumerator u q p := by
  simp only [ticketRoot, lightSumTo_eq, ticketPrice_eq, rootNumerator]

#print axioms ticketPrice_eq
#print axioms ticketRoot_eq

open Contacts Cover Batch
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse

/-- Check one ticket independently. The root needs no prefix column. -/
def ticketCharge (u q : ℕ) (L : Window → ℕ) (p : ℕ → Menu)
    (x : ℕ → ℕ × ℕ) (ordinary : ℕ → Window → ℕ) (wild : ℕ → ℕ → ℕ) (a : ℕ) : Bool :=
  if a = 0 then
    decide (prefixAmount q (ordinary 6) (wild 6) L * (x 0).2 ≤ (x 0).1 * 2^(192+144))
  else if a = 7 then
    decide (ticketRoot u q (p 6) * (x 7).2 ≤ (x 7).1 * (u^q * advanceUnit u 0 q (H q)))
  else
    decide (prefixAmount q (ordinary (7-a-1)) (wild (7-a-1))
      (ticketPrice u (7-a) q (p (a-1))) * (x a).2 ≤
      (x a).1 * (2^192 * advanceUnit u (7-a) q (H q)))

theorem TicketRecords.of_charges (D : Books) (cuts : Thresholds) (t : Fin 28)
    (ready : Reuse.ready D cuts t) (i : Fin 3) (L : Window → ℕ) (p : ℕ → Menu)
    (x : ℕ → ℕ × ℕ) (ordinary : ℕ → Window → ℕ) (wild : ℕ → ℕ → ℕ)
    (prefixes : ∀ j ≤ 6, ∀ k ≤ t.val+1, prefixSlice (t.val+1) k
      (Reuse.prescribed D (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2 j)
      (ordinary j) (wild j) = true)
    (charges : ∀ a < 8, ticketCharge (Event.width i) (t.val+1) L p x ordinary wild a = true) :
    TicketRecords D i (t.val+1) (cuts i t).1 (cuts i t).2 L p x := by
  refine TicketRecords.of_ready D cuts t ready i L p x ordinary wild prefixes ?_ ?_ ?_
  · have h := charges 0 (by decide)
    rw [ticketCharge, if_pos rfl, decide_eq_true_eq] at h
    exact h
  · intro a ha ha6
    have h := charges a (by omega)
    rw [ticketCharge, if_neg (show a ≠ 0 by omega), if_neg (show a ≠ 7 by omega),
      decide_eq_true_eq, show ticketPrice (Event.width i) (7-a) (t.val+1) (p (a-1)) =
        recordPrice (Event.width i) (7-a) (t.val+1) (p (a-1)) from
          funext (ticketPrice_eq _ _ _ _)] at h
    exact h
  · have h := charges 7 (by decide)
    rw [ticketCharge, if_neg (show (7:ℕ) ≠ 0 by decide), if_pos rfl,
      decide_eq_true_eq, ticketRoot_eq] at h
    exact h

#print axioms TicketRecords.of_charges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
