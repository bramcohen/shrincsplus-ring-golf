import Uniform2752InteriorJointPositionLaw

/-! JointPhysicalLists2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Contacts Paths Batch Law
open Uniform2752InteriorBandCore.Exact (Atom combine Obs pairObs rankAtom digitObs)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Finset
open Uniform2752InteriorBandCore.Exact (MaskIn choicesObs repeatObs forced tableObs)

open Uniform2752InteriorBandCore.Exact (cutTest trim trimLaw rankToken block)
variable {X : Type} {m : ℕ}
variable {C D : Type} [Fintype C] [Fintype D] (e : C ⊕ (D ⊕ Fin m) ≃ X)

def forceList := (univ : Finset D).toList.map fun x => e (.inr (.inl x))
def centerList := (univ : Finset C).toList.map fun x => e (.inl x)
def extraPos (i : Fin m) := e (.inr (.inr i))
def nameList := (forceList e ++ centerList e) ++ List.ofFn (extraPos e)

theorem nameFull (x : X) : x ∈ nameList e := by
  obtain ⟨c|d|i,rfl⟩ := e.surjective x
  · simp [nameList,centerList]
  · simp [nameList,forceList]
  · simp [nameList,List.mem_ofFn,extraPos]

theorem nameNodup : (nameList e).Nodup := by
  have f : (forceList e).Nodup :=
    (nodup_toList _).map (fun _ _ h => Sum.inl.inj (Sum.inr.inj (e.injective h)))
  have c : (centerList e).Nodup :=
    (nodup_toList _).map (fun _ _ h => Sum.inl.inj (e.injective h))
  have x : (List.ofFn (extraPos e)).Nodup :=
    List.nodup_ofFn.mpr (fun _ _ h => Sum.inr.inj (Sum.inr.inj (e.injective h)))
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨f,c,?_⟩,x,?_⟩
  · intro u hu v hv eq
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    cases e.injective eq
  intro u hu v hv eq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  rcases List.mem_append.mp hu with h|h
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    cases e.injective eq
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    cases e.injective eq

def nameBirth (M : MaskIn) (d : Fin m → AllowedDay M) (x : X) :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => M.force) (fun i => (d i).val.val+1)) (e.symm x)

theorem nameForce (M : MaskIn) (d : Fin m → AllowedDay M) (x : X) (hx : x ∈ forceList e) :
    nameBirth e M d x = M.force := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  simp [nameBirth]

theorem nameCenter (M : MaskIn) (d : Fin m → AllowedDay M) (x : X) (hx : x ∈ centerList e) :
    nameBirth e M d x = 0 := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  simp [nameBirth]

theorem nameExtra (M : MaskIn) (d : Fin m → AllowedDay M) (i : Fin m) :
    nameBirth e M d (extraPos e i) = (d i).val.val+1 := by
  simp [nameBirth,extraPos]

#print axioms nameFull
#print axioms nameNodup
#print axioms nameForce
#print axioms nameCenter
#print axioms nameExtra
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
