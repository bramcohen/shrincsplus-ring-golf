import Uniform2752LargeFirstReadMenuDensity
import Uniform2752RetainedSelection

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
namespace Board

open Retained

def tenPrices (e j : ℕ) (b : Bool) (s : ℕ) : Prices :=
  fun i => Recorded.alpha e j b s i.val

theorem ten_nn (e j : ℕ) (b : Bool) (s : ℕ) (i : Fin 10) :
    0 ≤ tenPrices e j b s i := by
  unfold tenPrices Recorded.alpha
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem spot_nn (e j : ℕ) (b : Bool) (s : ℕ) : 0 ≤ Recorded.spot e j b s := by
  unfold Recorded.spot
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem fee_nn (e j : ℕ) (b : Bool) (s : ℕ) : 0 ≤ Recorded.fee e j b s := by
  unfold Recorded.fee
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem quote_nn (e j : ℕ) (b : Bool) (s : ℕ) (i : Fin 8) :
    0 ≤ Recorded.cellQuote e j b s i := by
  unfold Recorded.cellQuote
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem cell_ask (e j : ℕ) (b : Bool) (s : ℕ) (x : Key) (hx : x ∈ retainedPool s) :
    Recorded.dated e j b (s+2+x.1.val) ≤ Recorded.askY e j b s (kind x) := by
  unfold Recorded.askY
  refine le_max_of_le_right ?_
  unfold kind
  split
  · refine le_max_of_le_left ?_
    exact le_of_eq (congrArg (Recorded.dated e j b) (by simp only; omega))
  rename_i interior
  have valid : x.2.val ≤ 2^x.1.val := (mem_filter.mp hx).2.1
  have pos : 0 < x.1.val := by
    by_contra! h
    have z : x.1.val = 0 := by omega
    rw [z,pow_zero] at valid interior
    omega
  refine le_max_of_le_right ?_
  simp only [if_neg (by omega : min 7 (8-x.1.val) ≠ 0)]
  exact le_of_eq (congrArg (Recorded.dated e j b) (by omega))

theorem cell_quote (w : Path) (e j : ℕ) (b : Bool) (s : ℕ) (x : Key)
    (hx : x ∈ retainedPool s) :
    Recorded.spot e j b (cellPoint w s x).1 ≤ Recorded.cellQuote e j b s (kind x) := by
  unfold Recorded.spot Recorded.cellQuote
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cell_ask e j b s x hx)) (by norm_num)

#print axioms ten_nn
#print axioms spot_nn
#print axioms fee_nn
#print axioms quote_nn
#print axioms cell_ask
#print axioms cell_quote
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
