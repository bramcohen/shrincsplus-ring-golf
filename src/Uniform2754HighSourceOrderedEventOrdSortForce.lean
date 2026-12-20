import Uniform2754HighSourceOrderedEventOrdSortGroup
import Uniform2754HighSourceOrderedEventOrdDrawBound
import Uniform2754HighSourceOrderedEventOrdRankMixOverflow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (b : Fin 11) (xs ys : List Helper)
  (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ)

theorem uniform_normal (i : Helper) : normalizedRow (uniformRow x b i) := by
  let _ := word_nonempty b
  have h : (Fintype.card (WordIndex b) : ℚ) ≠ 0 := by positivity
  constructor
  · intro u
    change 0 ≤ 1 / (Fintype.card (WordIndex b) : ℚ)
    positivity
  change (∑ _ : WordIndex b, 1 / (Fintype.card (WordIndex b) : ℚ)) = 1
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_div_assoc,mul_one,div_self h]

theorem force_count (c : Bool) :
    statusCount (xs.map force) c = if c then xs.length else 0 := by
  induction xs with
  | nil => cases c <;> simp [statusCount]
  | cons i xs ih =>
    unfold statusCount at *
    cases c <;> simp [force] at ih ⊢ <;> omega

theorem forced_book (h : ∀ i ∈ xs, readyFree k x b i) :
    meanTable k (4*b.val) none paid fee tail g
        ((((xs.map (wordRow b x)).map withHistory) ++ ys.map (uniformRow x b)).map forcedRow) =
      (xs.map (fun i => probability i.keep)).prod *
        bookPay k (4*b.val) none (xs.length + ys.length) 0 paid fee tail g
          (frequency (wordDigits b (readWord b x)) (wordDigits b)) := by
  rw [←mix_table,mix_force,mix_append,factor_mix k x b xs h,
    ←mix_append _ _ (fun zs => maskTable k (4*b.val) none paid fee tail g (zs.map force)),
    ←mix_force _ (maskTable k (4*b.val) none paid fee tail g),
    ←List.map_append,mix_table]
  have he : ((xs ++ ys).map (uniformRow x b)).map forcedRow =
      ((xs ++ ys).map force).map (uniformRow x b) := by
    rw [List.map_map,List.map_map]
    rfl
  rw [he,group_book,force_count,force_count,List.length_append]
  rfl

#print axioms forced_book
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
