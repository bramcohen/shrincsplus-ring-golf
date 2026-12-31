import Uniform2752InteriorJointInterleave
import Uniform2752InteriorJointTupleOrders

/-! JointStableDates2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival.DatedOrders
open Finset Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def sortedFibre (X : Type) [LinearOrder X] [Fintype X] {n : ℕ}
    (h : Fintype.card X = n) : Fin n ≃ X :=
  ((univ : Finset X).orderIsoOfFin (card_univ.trans h)).toEquiv.trans
    { toFun := fun x => x.val
      invFun := fun x => ⟨x,mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem sortedStrict (X : Type) [LinearOrder X] [Fintype X] {n : ℕ}
    (h : Fintype.card X = n) : StrictMono (sortedFibre X h) := by
  intro i j lt
  exact ((univ : Finset X).orderIsoOfFin (card_univ.trans h)).strictMono lt

variable {A : Type} [Fintype A] [DecidableEq A] (E : Fin 4 → Finset A)
abbrev Tagged := Σ i, ↥(E i)
def dateOf (x : Tagged E) : Fin 4 := x.1

def attachDate (i : Fin 4) : ↥(E i) ≃ Fibre (dateOf E) i :=
  Equiv.ofBijective (fun x => ⟨⟨i,x⟩,rfl⟩) (by
    constructor
    · intro x y eq
      have h : (⟨i,x⟩ : Tagged E) = ⟨i,y⟩ := congrArg Subtype.val eq
      simpa using h
    · rintro ⟨⟨j,x⟩,hj⟩
      change j = i at hj
      subst j
      exact ⟨x,rfl⟩)

variable {m : ℕ} (d : Fin m → Fin 4) (h : correct d (dateOf E))
include h in
theorem positionCount (i : Fin 4) : Fintype.card (Fibre d i) = (E i).card :=
  (h i).trans ((Fintype.card_congr (attachDate E i)).symm.trans (Fintype.card_coe _))

def positions (h : correct d (dateOf E)) (i : Fin 4) :=
  sortedFibre (Fibre d i) (positionCount E d h i)

theorem positionsStrict (h : correct d (dateOf E)) (i : Fin 4) :
    StrictMono fun j => (positions E d h i j).val :=
  fun _ _ lt => sortedStrict _ (positionCount E d h i) lt

def stable (h : correct d (dateOf E)) :
    (∀ i, Listing (E i)) ≃ MatchesBy d (dateOf E) :=
  Equiv.piCongrRight fun i => Equiv.equivCongr (positions E d h i) (attachDate E i)

theorem readFibre {K L : Type} {f : K → Fin 4} {g : L → Fin 4}
    (v : MatchesBy f g) (i : Fin 4) (x : Fibre f i) :
    assembleBy v x.val = (v i x).val := by
  rcases x with ⟨x,rfl⟩
  rfl

theorem stableRead (h : correct d (dateOf E)) (p : ∀ i, Listing (E i))
    (i : Fin 4) (j : Fin (E i).card) :
    assembleBy (stable E d h p) (positions E d h i j).val = ⟨i,p i j⟩ := by
  rw [readFibre (stable E d h p) i (positions E d h i j)]
  change (⟨i,p i ((positions E d h i).symm (positions E d h i j))⟩ : Tagged E) = _
  rw [Equiv.symm_apply_apply]

#print axioms sortedStrict
#print axioms positionCount
#print axioms positionsStrict
#print axioms readFibre
#print axioms stableRead
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival.DatedOrders
