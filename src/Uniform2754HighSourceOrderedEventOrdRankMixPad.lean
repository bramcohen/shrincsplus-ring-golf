import Uniform2754HighSourceOrderedEventOrdRankMixHistory
import Uniform2754HighSourceOrderedEventOrdOverflowForce

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α]

def forcedRow (r : RankRow α) : RankRow α :=
  { r with choice := fun u => force (r.choice u) }

theorem mix_force (rs : List (RankRow α)) (F : List Helper → ℚ) :
    mix (rs.map forcedRow) F = mix rs (fun xs => F (xs.map force)) := by
  induction rs generalizing F with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,mix,mix]
    apply sum_congr rfl
    intro u _
    rw [ih]
    rfl

theorem mix_append (rs ts : List (RankRow α)) (F : List Helper → ℚ) :
    mix (rs ++ ts) F = mix rs (fun xs => mix ts (fun ys => F (xs ++ ys))) := by
  induction rs generalizing F with
  | nil => rfl
  | cons r rs ih =>
    rw [List.cons_append,mix,mix]
    apply sum_congr rfl
    intro u _
    rw [ih]
    rfl

def normalizedRow (r : RankRow α) : Prop :=
  (∀ u, 0 ≤ r.mass u) ∧ ∑ u, r.mass u = 1

theorem pad_le (ts : List (RankRow α)) (ht : ∀ r ∈ ts, normalizedRow r)
    (b : ℚ) (F : List Helper → ℚ) (h : ∀ ys, b ≤ F ys) :
    b ≤ mix ts F := by
  induction ts generalizing F with
  | nil => exact h []
  | cons r ts ih =>
    obtain ⟨hn,he⟩ := ht r (by simp)
    rw [mix]
    calc
      b = ∑ u, r.mass u * b := by rw [←sum_mul,he,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro u _
        apply mul_le_mul_of_nonneg_left _ (hn u)
        exact ih (fun t h' => ht t (List.mem_cons_of_mem _ h')) _ (fun ys => h _)

#print axioms pad_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
