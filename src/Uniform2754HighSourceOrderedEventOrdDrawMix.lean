import Uniform2754HighSourceOrderedEventOrdDrawRestrict

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α] (rs : List (RankRow α))

theorem mix_weight (K : Ticket → Prop) (F : List Helper → Ticket → ℚ) :
    mix rs (fun xs => weight K (F xs)) =
      weight K (fun y => mix rs (fun xs => F xs y)) := by
  unfold weight avg
  simp only [div_eq_mul_inv,mix_scale]
  rw [mix_sum rs univ (fun y xs => if K y then F xs y else 0)]
  apply congrArg (· * (Fintype.card Ticket : ℚ)⁻¹)
  apply sum_congr rfl
  intro y _
  by_cases hy : K y <;> simp [hy,mix_zero]

variable (b : Fin 11) (x : Ticket) (i : Helper)

theorem word_partition (F : Ticket → ℚ) :
    (∑ u, weight (wordChoice b x i u).keep F) = weight i.keep F := by
  unfold weight avg
  rw [←sum_div,sum_comm]
  apply congrArg (· / (Fintype.card Ticket : ℚ))
  apply sum_congr rfl
  intro y _
  by_cases h : i.keep y <;> simp [wordChoice,h]

#print axioms word_partition
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
