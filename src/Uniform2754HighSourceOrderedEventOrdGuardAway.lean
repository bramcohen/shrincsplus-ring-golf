import Uniform2754HighSourceOrderedEventOrdGuardMixture
import Uniform2754HighSourceOrderedEventOrdGuardArriveCost
import Uniform2754HighSourceOrderedEventOrdGuardAtoms

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice

theorem single_cost (P : Ticket → Prop) (i : Fin 3) (s : Finset (Fin 3)) (a b : ℚ)
    (hp : probability P ≤ a * b) :
    probability (fun y => s = {i} ∧ P y) ≤ a * singleMass i s b := by
  by_cases h : s = {i}
  · simpa only [singleMass,h,if_true,true_and] using hp
  simp [h,singleMass,probability,Masks.ind,avgConst]

theorem four_cost (P A B C D : Ticket → Prop)
    (h : ∀ y, P y → (A y ∨ B y) ∨ (C y ∨ D y)) :
    probability P ≤ probability A + probability B + probability C + probability D := by
  rw [add_assoc]
  exact (prob_or_le P (fun y => A y ∨ B y) (fun y => C y ∨ D y) h).trans
    (add_le_add (prob_or_le _ A B (fun _ hy => hy)) (prob_or_le _ C D (fun _ hy => hy)))

variable (k : Fin 3) (x z : Ticket)

theorem away_law (ho : ¬onS k x z 44) (s : Finset (Fin 3)) (hs : s ≠ ∅) :
    probability (fun y => kept k x z y ∧
      relaxed (Event.terminal k y) (Event.terminal k x) = s) ≤
    probability (kept k x z) * background k x s := by
  have hS := single_cost _ 0 s _ _ (s_cost k x z)
  have hT := single_cost _ 1 s _ _ (t_cost k x z)
  have hR := single_cost _ 2 s _ _ (outer_cost k x z ho)
  have hM := mid_bound k x z ho s
  unfold background
  rw [if_neg hs,add_zero,mul_add,mul_add,mul_add]
  apply le_trans _ (add_le_add (add_le_add (add_le_add hS hT) hR) hM)
  apply four_cost
  rintro y ⟨hy,he⟩
  by_cases hr : outer (Event.terminal k y) (Event.terminal k x)
  · right
    left
    have hy' : (Event.terminal k y).x ≠ (Event.terminal k x).x :=
      fun h => ho ((hy.2.2 _ le_rfl).mp h)
    exact ⟨he.symm.trans (outer_only hy' hr),hy,hr⟩
  by_cases hm : (Event.terminal k y).mid = (Event.terminal k x).mid
  · exact Or.inr (Or.inr ⟨hy,hm,hr,he⟩)
  left
  rcases away_atoms hm (ne_of_eq_of_ne he hs) hr with ⟨h,e⟩ | ⟨h,e⟩
  · exact Or.inl ⟨he.symm.trans e,hy,hm,h⟩
  exact Or.inr ⟨he.symm.trans e,hy,hm,h⟩

#print axioms away_law
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
