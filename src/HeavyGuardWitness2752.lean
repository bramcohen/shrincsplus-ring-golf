import HeavyGuardColumns2752
import Mathlib.Data.Fintype.Perm

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower
open Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks

open Contacts.Masks

variable {L : Type} [Fintype L] (a : L → End) (b : End)

def useful {n : ℕ} (g : Fin n → L) (d : Fin n → ↥shifts) : Prop :=
  Function.Injective g ∧ (∀ j, b.x + (d j).val = (a (g j)).x) ∧
  ∀ i, (∃ l, (a l).x = b.x ∧ supplies (a l) b i) ∨ ∃ j, supplies (a (g j)) b i

-- Use one supplier per uncovered requirement as in FirstWitness at af03faba05.
theorem choose_names (h : Guard a b) :
    ∃ S : Finset L, S.card < 5 ∧
      ∀ g : Fin S.card → L, Function.Injective g → univ.image g = S →
        ∃ d, useful a b g d := by
  let need := univ.filter fun i => ¬ ∃ l, (a l).x = b.x ∧ supplies (a l) b i
  choose w hw using (splitGuard a b).mp h
  let S := need.image w
  have size : S.card ≤ 4 := calc
    _ ≤ need.card := card_image_le
    _ ≤ Fintype.card (Fin 4) := card_le_univ _
    _ = 4 := Fintype.card_fin _
  refine ⟨S,by omega,?_⟩
  intro g inj eq
  have region (j : Fin S.card) : (a (g j)).x ∈ regions b.x := by
    have mem : g j ∈ S := by rw [← eq]; exact mem_image_of_mem g (mem_univ j)
    obtain ⟨i,hi,he⟩ := mem_image.mp mem
    rw [← he]
    exact loc (fun e => (mem_filter.mp hi).2 ⟨w i,e,hw i⟩)
      (touchSupport (affectsTouch (suppliesAffects (hw i))))
  have step (j : Fin S.card) : ∃ d : ↥shifts, b.x + d.val = (a (g j)).x := by
    obtain ⟨d,hd,he⟩ := mem_image.mp (region j)
    exact ⟨⟨d,hd⟩,he⟩
  choose d hd using step
  refine ⟨d,inj,hd,?_⟩
  intro i
  by_cases hc : ∃ l, (a l).x = b.x ∧ supplies (a l) b i
  · exact Or.inl hc
  have mem : w i ∈ S := mem_image_of_mem w (mem_filter.mpr ⟨mem_univ _,hc⟩)
  rw [← eq] at mem
  obtain ⟨j,_,hj⟩ := mem_image.mp mem
  exact Or.inr ⟨j,by rw [hj]; exact hw i⟩

#print axioms choose_names
end GuardPower
end
end Uniform2752.Heavy.Middle
