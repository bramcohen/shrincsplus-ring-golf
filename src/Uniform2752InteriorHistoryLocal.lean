import Uniform2752InteriorHistoryHeads
import Uniform2752InteriorHistoryRecords
import Uniform2752InteriorHistoryExit

/-! At an unmatched site use a common cap for fresh and capped
released transitions. Charge each recorded exit at most once over
all extensions of the prefix. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Exit := Option (ℕ × ℕ)

def Priced (u owner s z : ℕ) (p : ℚ) (main separate : Exit) :=
  p ≤ rate u owner s z / 2048 ∨ p ≤ 1 / 2048 ∨
  ∃ x t, (main = some (x,t) ∨ separate = some (x,t)) ∧ p ≤ exitCost x t s z / 2048

theorem surcharge_nonneg (s z : ℕ) (e : Exit) : 0 ≤ surcharge s z e := by
  rcases e with _|⟨x,t⟩
  · exact le_rfl
  · exact le_max_right _ _

theorem Priced.bound {u owner s z : ℕ} {p : ℚ} {a e : Exit}
    (h : Priced u owner s z p a e) :
    p ≤ (max 1 (rate u owner s z) + (surcharge s z a + surcharge s z e)) / 2048 := by
  have la := surcharge_nonneg s z a
  have le := surcharge_nonneg s z e
  have one : (1 : ℚ) ≤ max 1 (rate u owner s z) := le_max_left _ _
  have fresh : rate u owner s z ≤ max 1 (rate u owner s z) := le_max_right _ _
  rcases h with h|h|⟨x,t,h,hp⟩
  · exact h.trans (div_le_div_of_nonneg_right
      (fresh.trans (le_add_of_nonneg_right (add_nonneg la le))) (by norm_num))
  · exact h.trans (div_le_div_of_nonneg_right
      (one.trans (le_add_of_nonneg_right (add_nonneg la le))) (by norm_num))
  refine hp.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  have cut : exitCost x t s z - 1 ≤ surcharge s z (some (x,t)) := le_max_left _ _
  rcases h with rfl|rfl <;> linarith only [one,cut,la,le]

#print axioms surcharge_nonneg
#print axioms Priced.bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh

namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}

open Labels Uniform2752InteriorBandRates

namespace Histories
variable {Ω Λ : Type} [Fintype Λ] {I : Finset ρ} {b : ι → ℚ}
    (D : Histories M I Ω Λ) {c : ρ → Conf ι} {rank : ι → ℕ}

theorem local_budget {y : ι} {f : ι → Λ} (free : ∀ t ∈ I, (c t).2 y = none)
    {u q s owner point : ℕ} (hu : 2 ≤ u) (hq : 0 < q) (card : Fintype.card Λ = q)
    (live : 1024 < u * 2^s) (hw : owner < u) (hz : point < 2049)
    {A : ℚ} {d : ℕ} {E : Finset Λ} (enough : d ≤ E.card)
    (B : M.B = 2048) (bill : b y = max (value (Uniform2752InteriorBandRates.basic u q s) - d) 0 + A)
    (main separate : Λ → Option ι → Fresh.Exit)
    (allow : ∑ l, (Fresh.surcharge s point (main l (Replay.latest (M.U I c) rank y f l)) +
      Fresh.surcharge s point (separate l (Replay.latest (M.U I c) rank y f l))) ≤ A)
    (hit : ∀ z : D.Ext c, Replay.agrees (M.U I c) rank y f (D.labs c z) →
      let l := D.labs c z y
      let r := Replay.latest (M.U I c) rank y (D.labs c z) l
      l ∉ E ∧ Fresh.Priced u owner s point (D.base z.val.1 y) (main l r) (separate l r)) :
    ∃ w, Replay.Budget (M.U I c) rank (M.basic I b c) (D.labs c) (D.need c) y f w := by
  let base := fun l => if l ∈ E then 0 else max 1 (Fresh.rate u owner s point)
  refine D.nonhead_at free hu hq card live hw hz enough B bill base _ ?_ ?_ ?_
    (fun l hl => if_pos hl) allow ?_
  · intro l
    unfold base
    split
    · exact le_rfl
    · exact zero_le_one.trans (le_max_left _ _)
  · intro l
    exact add_nonneg (Fresh.surcharge_nonneg _ _ _) (Fresh.surcharge_nonneg _ _ _)
  · intro l
    unfold base
    split
    · exact Or.inl zero_le_one
    · exact (le_total 1 (Fresh.rate u owner s point)).elim
        (fun h => Or.inr (max_eq_right h).le) (fun h => Or.inl (max_eq_left h).le)
  · intro z pre
    obtain ⟨out,h⟩ := hit z pre
    unfold base
    rw [if_neg out,Replay.latest_agrees pre]
    exact h.bound

#print axioms local_budget
end Histories
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
