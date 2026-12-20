import Uniform2754HighSourceOrderedEventOrdRankMixCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α]

def withHistory (r : RankRow α) : RankRow α :=
  { r with mass := fun u => r.mass u * probability (r.choice u).keep }

theorem mix_history (rs : List (RankRow α)) (F : List Helper → ℚ) :
    mix rs (fun xs => (xs.map (fun i => probability i.keep)).prod * F xs) =
      mix (rs.map withHistory) F := by
  induction rs generalizing F with
  | nil => simp [mix]
  | cons r rs ih =>
    rw [mix,List.map_cons,mix]
    apply sum_congr rfl
    intro u _
    simp only [List.map_cons,List.prod_cons,mul_assoc,withHistory]
    rw [mix_left,ih]

variable (k : Fin 3) (x : Ticket) (a : ℕ)

def fitsRow (r : RankRow α) : Prop :=
  ∀ u, 0 ≤ r.mass u ∧ FitsHelper k x a (r.choice u)

theorem mix_le (rs : List (RankRow α)) (hr : ∀ r ∈ rs, fitsRow k x a r)
    (F G : List Helper → ℚ)
    (h : ∀ xs : List Helper, xs.length = rs.length → (∀ i ∈ xs, FitsHelper k x a i) →
      F xs ≤ G xs) : mix rs F ≤ mix rs G := by
  induction rs generalizing F G with
  | nil => exact h [] rfl (by simp)
  | cons r rs ih =>
    rw [mix,mix]
    apply sum_le_sum
    intro u _
    obtain ⟨hu,hi⟩ := hr r (by simp) u
    apply mul_le_mul_of_nonneg_left _ hu
    apply ih (fun s hs => hr s (List.mem_cons_of_mem _ hs))
    intro xs hx hf
    apply h _ (by simp [hx])
    simpa using And.intro hi hf

#print axioms mix_history
#print axioms mix_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
