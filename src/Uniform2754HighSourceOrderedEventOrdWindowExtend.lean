import Uniform2754HighSourceOrderedEventOrdLinkRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


variable {α : Type} [Fintype α]

theorem mix_increasing (rs : List (RankRow α)) (hr : ∀ r ∈ rs, normalizedRow r)
    (F G : List Helper → ℚ) (h : ∀ xs, F xs ≤ G xs) : mix rs F ≤ mix rs G := by
  induction rs generalizing F G with
  | nil => exact h []
  | cons r rs ih =>
    rw [mix,mix]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (ih (fun s hs => hr s (List.mem_cons_of_mem _ hs)) _ _ (fun xs => h _))
      ((hr r (by simp)).1 i)

theorem extend_table (k : Fin 3) (a : ℕ) (paid : Res) (fee : Fin 4 → ℚ)
    (v : ℕ → ℚ) (g : ℕ) (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    (hn : ∀ i ≤ 16, 0 ≤ v i) (hm : ∀ i < 16, v i ≤ v (i+1))
    (rs ts : List (RankRow α)) (hr : ∀ r ∈ rs, normalizedRow r)
    (ht : ∀ t ∈ ts, normalizedRow t) :
    meanTable k a none paid fee v g rs ≤ meanTable k a none paid fee v g (rs ++ ts) := by
  rw [←mix_table,←mix_table,mix_append]
  apply mix_increasing rs hr
  intro xs
  apply pad_le ts ht
  intro ys
  rw [←table_ordinary,←table_ordinary]
  exact extend_many k a xs ys _ (benefits_group paid fee v g hf hn hm)

#print axioms extend_table
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
