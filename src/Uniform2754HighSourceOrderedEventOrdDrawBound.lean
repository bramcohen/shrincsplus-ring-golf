import Uniform2754HighSourceOrderedEventOrdDrawScale
import Uniform2754HighSourceOrderedEventOrdDrawSplit
import Uniform2754HighSourceOrderedEventOrdRankMixBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (b : Fin 11) (xs : List Helper)

theorem all_ready (h : ∀ i ∈ xs, readyFree k x b i) :
    ∀ r ∈ xs.map (wordRow b x), fitsRow k x (4*b.val) r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  exact ready_row b x i k (h i hi).1

variable (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)

theorem word_bound (h : ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    iidValue k x (4*b.val) xs (groupPay paid fee tail n) ≤
      (xs.map (fun i => probability i.keep)).prod *
        meanTable k (4*b.val) none paid fee tail n (xs.map (uniformRow x b)) := by
  rw [split_iid k x b]
  apply (mean_bound k x (4*b.val) _ paid fee tail n (by omega)
    (all_ready k x b xs h) hf hn hm).trans
  rw [←mix_table,factor_mix k x b xs h,mix_table]

theorem word_front_bound (d : Fin 4) (h : ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    iidValue k x (4*b.val) xs (frontGroup paid fee tail n d) ≤
      (2046/2045 : ℚ)^(xs.length * d.val) * ((xs.map (fun i => probability i.keep)).prod *
        meanTable k (4*b.val) (some d) paid fee tail n (xs.map (uniformRow x b))) := by
  rw [split_iid k x b]
  apply (mean_front_bound k x (4*b.val) _ paid fee tail n d (by omega)
    (all_ready k x b xs h) hf hn hm).trans
  rw [List.length_map,←mix_table,factor_mix k x b xs h,mix_table]

#print axioms word_bound
#print axioms word_front_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
