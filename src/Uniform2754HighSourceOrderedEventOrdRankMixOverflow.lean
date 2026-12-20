import Uniform2754HighSourceOrderedEventOrdRankMixPad
import Uniform2754HighSourceOrderedEventOrdRankMixTable
import Uniform2754HighSourceOrderedEventOrdMaskCalcOverflow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α] (k : Fin 3) (x : Ticket) (a : ℕ)
  (rs ts : List (RankRow α)) (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)

theorem mean_overflow (ht : a+4 ≤ 46)
    (hr : ∀ r ∈ rs, fitsRow k x a r) (hp : ∀ r ∈ ts, normalizedRow r)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    mix rs (fun xs => iidValue k x a xs (groupPay paid fee tail n)) ≤
      meanTable k a none paid fee tail n ((rs.map withHistory ++ ts).map forcedRow) := by
  rw [←mix_table,mix_force,mix_append,←mix_history]
  apply mix_le k x a rs hr
  intro xs _ hi
  rw [←mix_left]
  apply pad_le ts hp
  intro ys
  exact overflow_table k x a xs ys paid fee tail n ht hi hf hn hm

theorem mean_overflow_front (d : Fin 4) (ht : a+4 ≤ 46)
    (hr : ∀ r ∈ rs, fitsRow k x a r) (hp : ∀ r ∈ ts, normalizedRow r)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    mix rs (fun xs => iidValue k x a xs (frontGroup paid fee tail n d)) ≤
      meanTable k a none paid fee tail n ((rs.map withHistory ++ ts).map forcedRow) := by
  rw [←mix_table,mix_force,mix_append,←mix_history]
  apply mix_le k x a rs hr
  intro xs _ hi
  rw [←mix_left]
  apply pad_le ts hp
  intro ys
  exact overflow_front_table k x a xs ys paid fee tail n d ht hi hf hn hm

#print axioms mean_overflow
#print axioms mean_overflow_front
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
