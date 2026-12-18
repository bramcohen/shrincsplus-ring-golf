import Uniform2754ChainRepairGrouping
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
theorem coverSets {P X : Type} [DecidableEq X]
    (D : Finset X) (R : Finset P) (f : P → Finset X) (h : ∀ x∈D,∃ p∈R,x∈f p) :
    D.card ≤ ∑ p∈R,(f p).card :=
  (card_le_card (show D ⊆ R.biUnion f from fun x h' => mem_biUnion.mpr (h x h'))).trans card_biUnion_le

variable {X : Type} 
def sieve (S : Fin n → Finset X) (f : Fin n → X → Prop) :=
  fun i => (S i).filter (f i)

theorem within {S : Fin n → Finset X} {f : Fin n → X → Prop} {x : Fin n → X} :
    x ∈ Fintype.piFinset (sieve S f) ↔ x∈Fintype.piFinset S ∧ ∀ i,f i (x i) := by
  simp only [sieve,Fintype.mem_piFinset,mem_filter,forall_and]

def jointCount (S : Fin n → Finset X) (P : (Fin n → X) → Prop) :=
  ((Fintype.piFinset S).filter P).card

theorem splitCount {I : Type} [DecidableEq X] (S : Fin n → Finset X) (P : (Fin n → X) → Prop)
    (R : Finset I) (f : I → Fin n → X → Prop) (g : I → (Fin n → X) → Prop)
    (h : ∀ x,P x → ∃ j∈R,(∀ i,f j i (x i)) ∧ g j x) :
    jointCount S P ≤ ∑ j∈R,jointCount (sieve S (f j)) (g j) := by
  unfold jointCount
  apply coverSets
  intro x m
  obtain ⟨w,b⟩ := mem_filter.mp m
  obtain ⟨j,u,p,q⟩ := h x b
  exact ⟨j,u,mem_filter.mpr ⟨within.mpr ⟨w,p⟩,q⟩⟩
#print axioms splitCount
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

