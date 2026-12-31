import Uniform2754ChainHistoryFlow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H]
def population (s : H → Kind) (c : Kind) := (univ.filter fun j => s j = c).card
def entered (s : H → Kind) (r : H → Choice) (c : Kind) :=
 (univ.filter fun j => s j = c ∧ (r j).shape ≠ .dark).card
def produced (r : H → Choice) (c : Kind) :=
 (univ.filter fun j => (r j).shape ≠ .dark ∧ output (r j) = c).card
def recurred (s : H → Kind) (r : H → Choice) (v : H → Kind) : Prop :=
 population v .center = produced r .center ∧
 population v .two = produced r .two ∧
 population v .one = population s .two + produced r .one ∧
 population v .fresh = population s .one ∧
 population v .older + entered s r .fresh = population s .fresh ∧
 population v .free + entered s r .free + entered s r .older =
  population s .free + population s .older
theorem equations (s : H → Kind) (r : H → Choice) (v : H → Kind)
  (flow : ∀ j, v j = stepKind (s j) (r j))
  (off : ∀ j, (s j = .one ∨ s j = .two) → (r j).shape = .dark)
  (live : ∀ j, s j = .center → (r j).shape ≠ .dark) :
  recurred s r v := by
 unfold recurred population produced entered
 simp only [card_eq_sum_ones,sum_filter,←sum_add_distrib]
 have other (j : H) : output (r j) = .center ∨ output (r j) = .two ∨ output (r j) = .one := by
  unfold output
  split_ifs <;> simp
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 all_goals
  apply sum_congr rfl
  intro j _
  rw [flow,stepKind]
  by_cases d : (r j).shape = .dark
  · have h := mt (live j) (not_not.mpr d)
    cases e : s j <;> simp [d,shift,e] at h ⊢
  · have no := not_or.mp (mt (off j) d)
    rcases other j with t|t|t <;> simp [d,t,no.1,no.2]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
