import Uniform2754OrdinaryHistoryArrivalState
import Alias29ContactsPairUnique
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {H : Type} {u b : ℕ} {g : H → Status}
    {f : Fin 4 → Bool} {m : Mask} {a : Labeling m H}

def tagged (g : H → Status) (w r : ℕ) (j : H) :=
  ∃ i,g j = .released w i r true

def unique (g : H → Status) :=
  ∀ w r, r=2 ∨ r=4 → ∀ j k,tagged g w r j → tagged g w r k → j=k

theorem rootsUnique [DecidableEq H] (K : Finset H) : unique (rootGroup K) := by
  rintro w r _ j k ⟨i,e⟩ _
  unfold rootGroup at e
  split at e <;> contradiction

theorem oldMark {w r : ℕ} {j : H} {R : H → Choice} (h : w ≠ b)
    (t : tagged (afterwards b g defer R) w r j) : tagged g w r j := by
  obtain ⟨i,e⟩ := t
  unfold afterwards Status.after at e
  split_ifs at e
  · exact ⟨i,e⟩
  exact False.elim (h (Status.released.inj e).1.symm)

theorem newMark {r : ℕ} {j : H} {R : H → Choice} (d : domain b g)
    (t : tagged (afterwards b g defer R) b r j) :
    (R j).radius = r ∧ (four R j ∨ two R j) := by
  obtain ⟨i,e⟩ := t
  unfold afterwards Status.after at e
  split_ifs at e
  · have hj := d j
    rw [e] at hj
    exact False.elim ((lt_irrefl b) hj.1)
  have k := Status.released.inj e
  exact ⟨k.2.2.1,of_decide_eq_true k.2.2.2⟩

theorem retainUnique (d : domain b g) (h : unique g) (i : Choices g u b f (role a)) :
    unique (afterwards b g defer (picked i)) := by
  intro w r hr j k x y
  by_cases eq : w=b
  · subst w
    obtain ⟨p,hj⟩ := newMark d x
    obtain ⟨q,hk⟩ := newMark d y
    rcases hj with hj|hj <;> rcases hk with hk|hk
    · exact onlyFour i j k hj hk
    · have := isTwo _ _ hk
      have := hj.1
      omega
    · have := isTwo _ _ hj
      have := hk.1
      omega
    exact uniqueTwo _ _ _ hj hk
  exact h _ _ hr _ _ (oldMark eq x) (oldMark eq y)

#print axioms retainUnique
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
