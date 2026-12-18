import Uniform2754ChainPrefixProofJoin
import Uniform2754ChainPrefixProofBeginning
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open _root_.Alias29.Radix



variable {ι : Type} [DecidableEq ι]
def combined (s : Finset ι) (F : ι → Sheet) : Sheet where
  kept := fun i w => ∑ j ∈ s, (F j).kept i w
  other := fun i k r => ∑ j ∈ s, (F j).other i k r

def Major (s : Finset ι) (F : ι → Sheet) (H : Sheet) :=
  (∀ i w, (∑ j ∈ s, (F j).kept i w) ≤ H.kept i w) ∧
  (∀ i k r, (∑ j ∈ s, (F j).other i k r) ≤ H.other i k r)

theorem majorSelf (s : Finset ι) (F : ι → Sheet) : Major s F (combined s F) :=
  ⟨fun _ _ => le_rfl,fun _ _ _ => le_rfl⟩

theorem majorBoost {s : Finset ι} {F : ι → Sheet} {H : Sheet} (h : Major s F H) :
    Major s (fun j => boosted (F j)) (boosted H) :=
  ⟨fun i w => h.1 i (Badges.boost w),h.2⟩

theorem majorStep (u b n bits : ℕ) (A : Deck) (C : Switches) (hu : Width u)
    (ok : Agrees A n u b) {s : Finset ι} {F : ι → Sheet} {H : Sheet} (h : Major s F H) :
    Major s (fun j => nextSheet u b n bits A C (F j)) (spare (nextSheet u b n bits A C H) s.card) := by
  induction s using Finset.induction_on generalizing H with
  | empty => simp [Major]
  | @insert a s ha ih =>
    have add : JointSheet (F a) (combined s F) H := by
      simpa only [Major,sum_insert ha,combined,JointSheet] using h
    have v := joinNext u b n bits A C hu ok add
    have y := ih (majorSelf s F)
    constructor
    · intro i w
      rw [sum_insert ha]
      have m := y.1 i w
      have t := v.1 i w
      simp only [spare,card_insert_of_notMem ha] at m t ⊢
      omega
    intro i k r
    rw [sum_insert ha]
    have m := y.2 i k r
    have t := v.2 i k r
    simp only [spare,card_insert_of_notMem ha] at m t ⊢
    omega

#print axioms majorStep

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
