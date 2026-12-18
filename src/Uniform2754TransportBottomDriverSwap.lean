import Uniform2754TransportJoint
namespace Uniform2754.Menu.Transport.Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option exponentiation.threshold 550

abbrev Coins (I : Type) := I × Label → Answer
def Valid {I : Type} (draw : Coins I) := ∀ j, label (draw j) = j.2

variable {I C : Type} (k : I → C) (inj : Function.Injective k)
    (T : C → Answer) (d : Coins I)

/-- Exchange one conditional draw for each distinct selected cell. The
draw table has an independent slot for every possible reduced value. -/
def replace : C → Answer :=
  Function.extend k (fun i => d (i,label (T (k i)))) T

def save : Coins I := fun j =>
  if j.2 = label (T (k j.1)) then T (k j.1) else d j

include inj in
theorem on_key (i : I) : replace k T d (k i) = d (i,label (T (k i))) :=
  inj.extend_apply _ _ i

theorem off_key {c : C} (h : ¬∃ i, k i = c) : replace k T d c = T c := by
  simp [replace,Function.extend,h]

theorem valid (good : Valid d) : Valid (save k T d) := by
  intro j
  rw [save]
  split
  · exact (by assumption : j.2 = label (T (k j.1))).symm
  exact good _

include inj
theorem reduced (good : Valid d) (c : C) : label (replace k T d c) = label (T c) := by
  by_cases h : ∃ i, k i = c
  · obtain ⟨i,rfl⟩ := h
    rw [on_key k inj]
    exact good _
  rw [off_key k T d h]

theorem retained (good : Valid d) (i : I) :
    d (i,label (replace k T d (k i))) = replace k T d (k i) := by
  rw [reduced k inj T d good,on_key k inj]

theorem involution (good : Valid d) :
    (replace k (replace k T d) (save k T d),save k (replace k T d) (save k T d)) = (T,d) := by
  apply Prod.ext
  · funext c
    by_cases h : ∃ i, k i = c
    · obtain ⟨i,rfl⟩ := h
      change replace k (replace k T d) (save k T d) (k i) = T (k i)
      rw [on_key k inj,reduced k inj T d good,save]
      simp
    · exact (off_key k _ _ h).trans (off_key k _ _ h)
  · funext j
    change save k (replace k T d) (save k T d) j = d j
    rw [save,reduced k inj T d good]
    split
    · rename_i e
      rw [on_key k inj T d,← e]
    · rename_i e
      rw [save,if_neg e]

#print axioms involution
end
end Uniform2754.Menu.Transport.Fiber
