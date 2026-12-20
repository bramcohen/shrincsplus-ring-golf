import Uniform2754HighSourceOrderedEventOrdRankMixCount
import Uniform2754HighSourceOrderedEventOrdMaskCalcTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α]

theorem mix_length (rs : List (RankRow α)) (F G : List Helper → ℚ)
    (h : ∀ xs : List Helper, xs.length = rs.length → F xs = G xs) :
    mix rs F = mix rs G := by
  induction rs generalizing F G with
  | nil => exact h [] rfl
  | cons r rs ih =>
    rw [mix,mix]
    apply sum_congr rfl
    intro u _
    apply congrArg (r.mass u * ·)
    apply ih
    intro xs hx
    exact h _ (by simp [hx])

variable (k : Fin 3) (a : ℕ) (p : Phase) (paid : Res) (fee : Fin 4 → ℚ)
  (tail : ℕ → ℚ) (n : ℕ) (rs : List (RankRow α))

def meanTable : ℚ :=
  ∑ S : Res, (∑ j ∈ range (rs.length+1),
    meanCounts k a p S rs j * tail (min 16 (n+j))) * multiplier p paid fee S

theorem mix_table :
    mix rs (maskTable k a p paid fee tail n) =
      meanTable k a p paid fee tail n rs := by
  let F := fun (S : Res) (xs : List Helper) =>
    (∑ j ∈ range (rs.length+1), counts k a p S xs j * tail (min 16 (n+j))) *
      multiplier p paid fee S
  rw [mix_length rs _ (fun xs => ∑ S, F S xs) (by
    intro xs h
    simp only [maskTable,h,F]),mix_sum,meanTable]
  apply sum_congr rfl
  intro S _
  unfold F
  rw [mix_scale,mix_sum]
  simp only [mix_scale,mix_counts]

#print axioms mix_table
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
