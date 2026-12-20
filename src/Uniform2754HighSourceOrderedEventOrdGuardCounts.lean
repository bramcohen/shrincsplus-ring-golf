import Uniform2754HighSourceOrderedEventOrdGuardCanonical

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
abbrev Atoms := Finset (Fin 3)

def avoids {α : Type} [Fintype α] (f : α → Atoms) (J : Atoms) : ℕ :=
  (univ.filter (fun i => Disjoint (f i) J)).card

theorem avoid_fraction {α : Type} [Fintype α] (f : α → Atoms) (J : Atoms) :
    (∑ s : Atoms, if Disjoint s J then law f s else 0) =
      (avoids f J : ℚ) / Fintype.card α := by
  unfold law avoids
  simp only [←sum_boole,sum_div,ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (f i)]
  · by_cases h : Disjoint (f i) J <;> simp [h]
  · intro s _ hs
    simp [Ne.symm hs]
  simp

def allowance (J : Atoms) (i : Fin 3) (a : ℕ) := if i ∈ J then 0 else a

theorem single_fraction (J : Atoms) (i : Fin 3) (a : ℕ) :
    (∑ s : Atoms, if Disjoint s J then singleMass i s (a/2048) else 0) =
      (allowance J i a : ℚ)/2048 := by
  rw [sum_eq_single ({i} : Atoms)]
  · by_cases hi : i ∈ J <;> simp [singleMass,allowance,hi]
  · intro s _ hs
    simp [singleMass,hs]
  simp

#print axioms avoid_fraction
#print axioms single_fraction
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
