import Uniform2752InteriorBandExitStep
import Uniform2752InteriorBandAllowances
import Uniform2752InteriorHistoryMatch
import Uniform2752InteriorHistoryReplay

open scoped Classical
set_option autoImplicit false

/-! The single immediate exit following a non-arriving near witness
uses the separate exit unit, including at guard date 44. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Finset Sieve.Large.Direct.Frame
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section

theorem single_exit {j i x s z : ℕ} {triple guard : Bool}
    (hj : j ≤ 27) (age : i ≤ 5) (short : triple = true → i ≤ 1)
    (atGuard : guard = true → s = 44)
    (sep : reaches x (s-(j+i+2)) z → (if guard then 9 else 10) ≤ s-(j+i+2)) :
    surcharge s z (some (x,j+i+1)) ≤ exitUnit triple (s-j) := by
  have ten : reaches x (s-(j+i+1+1)) z → 10 ≤ s-(j+i+1+1) := by
    intro reach
    cases guard
    · exact sep reach
    · have := atGuard rfl
      omega
  rw [surcharge]
  by_cases big : 1 < exitCost x (j+i+1) s z
  · obtain ⟨whereAt,cap⟩ := cost_support (g := false) ten big
    simp only [exitsAt,Bool.false_eq_true,false_and,or_false] at whereAt
    have inRange : 12 ≤ s-j ∧ s-j < (if triple then 14 else 18) := by
      cases triple
      · simp only [Bool.false_eq_true,if_false]; omega
      · have := short rfl
        simp only [if_true]; omega
    rw [exitUnit,if_pos inRange]
    norm_num at cap
    exact max_le (by linarith) zero_le_one
  · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp big))]
    by_cases inside : 12 ≤ s-j ∧ s-j < (if triple then 14 else 18)
    · rw [exitUnit,if_pos inside]
      exact zero_le_one
    · simpa only [exitUnit,if_neg inside] using (le_refl (0 : ℚ))

theorem extra_sum {Λ : Type} [Fintype Λ] {a e : Λ → ℚ} {A unit : ℚ}
    (main : ∑ l, a l ≤ A) (l₀ : Λ) (only : ∀ l, l ≠ l₀ → e l = 0)
    (bound : e l₀ ≤ unit) :
    ∑ l, (a l + e l) ≤ A + unit := by
  rw [sum_add_distrib]
  apply add_le_add main
  rw [sum_eq_single_of_mem l₀ (mem_univ _) (fun l _ ne => only l ne)]
  exact bound

#print axioms single_exit
#print axioms extra_sum
end

/-! At an unmatched site use a common cap for fresh and capped
released transitions. Charge each recorded exit at most once over
all extensions of the prefix. -/
noncomputable section
open Finset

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
noncomputable section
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

/-! Supply the common exit allowance for the prefix. Only one
label may have a separate immediate exit. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Finset Uniform2752InteriorBandRates Sieve.Large.Direct.Frame
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 800000

variable {Λ : Type} [Fintype Λ]

theorem allowance (I : Inputs) (k : Fin 3) (width : I.u = 16 ↔ k = 0)
    (E : Fin 9 → Finset Λ)
    (limit : Reentry.InteriorFold.Bands.adjusted k (fun b => (E b).card) ≤ I.e)
    (s z : ℕ) (g triple : Bool) (hs : s ≤ 45) (guard : g = true → s = 44)
    (last separate : Λ → Exit)
    (record : ∀ l x t, last l = some (x,t) → ∀ b : Fin 9, t / 4 = b.val → l ∈ E b)
    (sep : ∀ l x t, last l = some (x,t) → reaches x (s-(t+1)) z →
      (if g then 9 else 10) ≤ s-(t+1))
    (hj : I.j ≤ 27) (l₀ : Λ) (only : ∀ l, l ≠ l₀ → separate l = none)
    (near : ∀ x t, separate l₀ = some (x,t) →
      ∃ i, i ≤ 5 ∧ (triple = true → i ≤ 1) ∧ t = I.j+i+1 ∧
        (reaches x (s-(I.j+i+2)) z → (if g then 9 else 10) ≤ s-(I.j+i+2))) :
    ∑ l, (surcharge s z (last l) + surcharge s z (separate l)) ≤
      (extra I s g : ℚ) + exitUnit triple (s-I.j) := by
  refine extra_sum (exit_sum I k width E limit s z g hs guard last record sep) l₀ ?_ ?_
  · intro l ne
    rw [only l ne,surcharge]
  · cases eq : separate l₀ with
    | none =>
      rw [surcharge]
      unfold exitUnit
      split <;> norm_num
    | some p =>
      obtain ⟨x,t⟩ := p
      obtain ⟨i,age,short,rfl,fit⟩ := near x t eq
      exact single_exit hj age short guard fit

#print axioms allowance
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
