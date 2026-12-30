import Uniform2752InteriorHistoryHeads
import Uniform2752InteriorHistorySweep

/-! The rank and label of each stored excess determine the forced
part of the local budgets. Only unmatched extensions need pricing. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}

open Labels
namespace Histories
variable {Ω Λ : Type} [Fintype Λ] {I : Finset ρ} {b : ι → ℚ}
    (D : Histories M I Ω Λ)

theorem linked_of_last {c : ρ → Conf ι} {rank : ι → ℕ} (z : D.Ext c)
    (last : ∀ z : D.Ext c, ∀ y ∈ (D.src z.val.1).heads,
      rank ((D.src z.val.1).tail y) < rank y ∧
      D.label z.val.1 ((D.src z.val.1).tail y) = D.label z.val.1 y) :
    D.Linked c rank := by
  intro t _ y x he
  have atEach (u : D.Ext c) : rank x < rank y ∧ D.labs c u x = D.labs c u y := by
    have eq := congrArg (fun a : ρ → Conf ι => (a t).2 y) u.property.2.2
    have e : ((D.src u.val.1).config u.val.2 t).2 y = some x := eq.symm.trans he
    simp only [Plan.Sources.config] at e
    split at e
    · rename_i hy
      have tx := Option.some.inj e
      rw [← tx]
      exact last u y (u.property.2.1 hy.1)
    · contradiction
  exact ⟨(atEach z).1,fun u => (atEach u).2⟩

theorem bound (fallback : Λ) (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y)
    (rank : (ρ → Conf ι) → ι → ℕ)
    (inj : ∀ c, M.ok I c → Set.InjOn (rank c) (M.U I c))
    (last : ∀ c, M.ok I c → ∀ z : D.Ext c, ∀ y ∈ (D.src z.val.1).heads,
      rank c ((D.src z.val.1).tail y) < rank c y ∧
      D.label z.val.1 ((D.src z.val.1).tail y) = D.label z.val.1 y)
    (nonhead : ∀ c, M.ok I c → ∀ y ∈ M.U I c, (∀ t ∈ I, (c t).2 y = none) →
      ∀ f, (∃ z : D.Ext c, Replay.agrees (M.U I c) (rank c) y f (D.labs c z)) →
      ∃ w, Replay.Budget (M.U I c) (rank c) (M.basic I b c) (D.labs c) (D.need c) y f w) :
    D.amount ≤ M.total I b := by
  have live : ∀ c, M.ok I c → Replay.Live (M.U I c) (rank c) (M.basic I b c)
      (D.labs c) (D.need c) := by
    intro c ok y hy f ext
    by_cases free : ∀ t ∈ I, (c t).2 y = none
    · exact nonhead c ok y hy free f ext
    obtain ⟨z,_⟩ := ext
    exact D.forced_at ok (D.linked_of_last z (last c ok)) y f free
  obtain ⟨a,ha⟩ := D.replay fallback h b0 rank inj live
  exact ha.trans (a.compare (Fintype.card_pos_iff.mpr ⟨fallback⟩) h)

#print axioms linked_of_last
#print axioms bound
end Histories
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
