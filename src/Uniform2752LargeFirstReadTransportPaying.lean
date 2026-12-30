import Uniform2752LargeFirstReadTransportOffer
import Uniform2752LargeFirstReadMenuQuote
import Uniform2752LargeFirstReadTransportPath

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Columns Contacts.Sieve.Columns.Fanout Retained
namespace Board

open Fanout
variable {j l f s : ℕ} {g : Bool} {v : Interval}

theorem paying_info (h : s ∈ paying j l f g v) :
    s ≤ v.start ∧ v.start-s ∈ lags g ∧ wireActive j v.start l f (v.start-s) := by
  obtain ⟨_,ne,inc,low,high⟩ := mem_filter.mp h
  have le : s ≤ v.start := by omega
  refine ⟨le,mem_Ico.mpr ⟨by omega,by omega⟩,Nat.sub_le _ _,?_⟩
  rw [Nat.sub_sub_self le]
  exact ⟨ne,inc⟩

theorem paying_prices (e : ℕ) (b : Bool) (h : s ∈ paying j l f g v) :
    pricesAt (wireRows e j b v.start l f) (2^25) (v.start-s) = tenPrices e j b s := by
  obtain ⟨le,lag,ok⟩ := paying_info h
  obtain ⟨lo,hi⟩ := mem_Ico.mp lag
  funext i
  rw [wire_value _ _ _ _ _ _ _ (by split at lo <;> omega) hi,if_pos ok,Nat.sub_sub_self le]
  rfl

theorem paying_injective (j l f : ℕ) (g : Bool) (v : Interval) :
    Set.InjOn (fun s => v.start-s) (paying j l f g v) := by
  intro x hx y hy eq
  have a := (paying_info hx).1
  have b := (paying_info hy).1
  dsimp only at eq
  omega

theorem wire_positive (e j : ℕ) (b : Bool) (t l f n : ℕ) (i : Fin 10) :
    0 ≤ pricesAt (wireRows e j b t l f) (2^25) n i := by
  unfold pricesAt vector
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

#print axioms paying_info
#print axioms paying_prices
#print axioms paying_injective
#print axioms wire_positive
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
