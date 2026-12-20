import Uniform2754HighSourceOrderedEventOrdProbeCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- At a fixed target, each helper can range over a finite set of
rank patterns. We allow unnormalized weights to include the history mass. -/
structure RankRow (α : Type) where
  choice : α → Helper
  mass : α → ℚ

variable {α : Type} [Fintype α]

def mix : List (RankRow α) → (List Helper → ℚ) → ℚ
  | [], F => F []
  | r :: rs, F => ∑ u, r.mass u * mix rs (fun xs => F (r.choice u :: xs))

theorem mix_add (rs : List (RankRow α)) (F G : List Helper → ℚ) :
    mix rs (fun xs => F xs + G xs) = mix rs F + mix rs G := by
  induction rs generalizing F G with
  | nil => rfl
  | cons r rs ih =>
    simp only [mix,ih,mul_add,sum_add_distrib]

theorem mix_scale (rs : List (RankRow α)) (F : List Helper → ℚ) (c : ℚ) :
    mix rs (fun xs => F xs * c) = mix rs F * c := by
  induction rs generalizing F with
  | nil => rfl
  | cons r rs ih =>
    simp only [mix,ih,sum_mul,mul_assoc]

theorem mix_sum {β : Type} [DecidableEq β] (rs : List (RankRow α)) (A : Finset β)
    (F : β → List Helper → ℚ) :
    mix rs (fun xs => ∑ j ∈ A, F j xs) = ∑ j ∈ A, mix rs (F j) := by
  induction A using Finset.induction_on with
  | empty => simpa using mix_scale rs (fun _ => 0) 0
  | insert i A hi ih =>
    simp only [sum_insert hi,mix_add,ih]

#print axioms mix_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
