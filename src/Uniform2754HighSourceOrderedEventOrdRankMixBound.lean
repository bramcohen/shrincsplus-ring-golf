import Uniform2754HighSourceOrderedEventOrdRankMixHistory
import Uniform2754HighSourceOrderedEventOrdRankMixTable
import Uniform2754HighSourceOrderedEventOrdMaskCalcBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α] (k : Fin 3) (x : Ticket) (a : ℕ)
  (rs : List (RankRow α)) (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)

theorem mean_bound (ht : a+4 ≤ 46) (hr : ∀ r ∈ rs, fitsRow k x a r)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    mix rs (fun xs => iidValue k x a xs (groupPay paid fee tail n)) ≤
      meanTable k a none paid fee tail n (rs.map withHistory) := by
  rw [←mix_table,←mix_history]
  apply mix_le k x a rs hr
  intro xs _ hi
  exact direct_table k x a xs paid fee tail n ht hi hf hn hm

theorem mean_front_bound (d : Fin 4) (ht : a+4 ≤ 46) (hr : ∀ r ∈ rs, fitsRow k x a r)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    mix rs (fun xs => iidValue k x a xs (frontGroup paid fee tail n d)) ≤
      (2046/2045 : ℚ)^(rs.length * d.val) *
        meanTable k a (some d) paid fee tail n (rs.map withHistory) := by
  rw [←mix_table,←mix_history,←mix_left]
  apply mix_le k x a rs hr
  intro xs hl hi
  rw [←hl]
  exact direct_front_table k x a xs paid fee tail n d ht hi hf hn hm

#print axioms mean_bound
#print axioms mean_front_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
