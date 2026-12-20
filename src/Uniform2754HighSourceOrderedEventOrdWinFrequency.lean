import Uniform2754HighSourceOrderedEventOrdWinAverage

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α]

/-- For a fixed target, count the words that lose strictly to the
target on every day in T. -/
def winCount (x : Fin 4 → ℕ) (book : α → Fin 4 → ℕ) (T : Days) :=
  (univ.filter (fun u => ∀ d ∈ T, book u d < x d)).card

def frequency (x : Fin 4 → ℕ) (book : α → Fin 4 → ℕ) (T : Days) : ℚ :=
  winCount x book T / (Fintype.card α : ℚ)

theorem loss_frequency (r : RankRow α) (x : Fin 4 → ℕ) (book : α → Fin 4 → ℕ)
    (mass : ℚ) (hm : ∀ u, r.mass u = mass / Fintype.card α)
    (hd : ∀ u d, (r.choice u).pattern d = decide (x d ≤ book u d)) (T : Days) :
    lossTable r T = mass * frequency x book T := by
  have h : ∀ u, loses (r.choice u).pattern T =
      if ∀ d ∈ T, book u d < x d then 1 else 0 := by
    intro u
    simp [loses,hd]
  unfold lossTable frequency winCount
  simp only [hm,h,mul_ite,mul_one,mul_zero,←sum_filter,sum_const,nsmul_eq_mul]
  ring

theorem uniform_frequency (r : RankRow α) (x : Fin 4 → ℕ) (book : α → Fin 4 → ℕ)
    (hm : ∀ u, r.mass u = 1 / Fintype.card α)
    (hd : ∀ u d, (r.choice u).pattern d = decide (x d ≤ book u d)) :
    lossTable r = frequency x book := by
  funext T
  simpa using loss_frequency r x book 1 hm hd T

#print axioms uniform_frequency
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
