import Alias29ContactsPairIdle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {u b : ℕ} {p : Pick H} {m : Mask} {w : Window} (f : Fin 4 → Bool) (v : Bool) (t : Quad) (X : ℚ)

theorem factoryProduct (u b : ℕ) (h : ∀ j, (g j).live=true → p j=none) (r : Fits 0 g w) (e : Labeling m H)
    (c : colored hue p e) : (∏ j, single u b f (role e j) (g j) (p j) v t X) =
      stripeProduct u b (Fintype.card H) w.k (load p) m f v t X := by
  let S := atAge 0 g 0
  have eq (j : H) : j∈S ↔ (g j).live=true := by simp [S,atAge,(legalAge (r.reach.1 j)).1]
  have dis : ∀ j∈S, p j=none := fun j hj => h j ((eq j).mp hj)
  rw [←prod_sdiff (subset_univ (univ.image e)),prod_image e.injective.injOn,stripeProduct,
    ←r.k,←absentSize]
  congr 1
  · apply freeRoom c S dis
    intro j hj
    have ne : ¬∃ y, e y=j := by simpa using (mem_sdiff.mp hj).2
    rw [role,dif_neg ne]
    split
    · rename_i hj
      rw [dis j hj]
      have l := (eq j).mp hj
      cases a : g j <;> simp [a,Status.live] at l ⊢
    rename_i hj
    rw [singleOff f v t X (mt (eq j).mpr hj)]
    cases p j <;> rfl
  apply prod_congr rfl
  intro y _
  have h0 : (g (e y)).live ≠ true := by
    intro z
    have t := h _ z
    rw [c y] at t
    contradiction
  rw [roleAt,c y,singleOff f v t X h0]

theorem factorySum (u b : ℕ) (h : ∀ j, (g j).live=true → p j=none) (r : Fits 0 g w) (m : Mask) :
    (∑ e : Labeling m H, ∏ j, single u b f (role e j) (g j) (p j) v t X) =
      tallyProduct u b (Fintype.card H) w.k (load p) m f v t X := by
  rw [tallyProduct,←stripeCount,←nsmul_eq_mul,←sum_const, sum_filter]
  apply sum_congr rfl
  intro e _
  split
  · exact factoryProduct f v t X u b h r e ‹_›
  exact uncolored f v t X e ‹_›
abbrev Factory (k : ℕ) (n : Bool → ℕ) := Fin k ⊕ Fin (n false) ⊕ Fin (n true)
def factoryPick (k : ℕ) (n : Bool → ℕ) : Pick (Factory k n)
  | .inl _ => none
  | .inr (.inl _) => some false
  | .inr (.inr _) => some true
def factorySet (k : ℕ) (n : Bool → ℕ) := univ.filter (fun j => factoryPick k n j=none)
def factoryGroup (k : ℕ) (n : Bool → ℕ) := rootGroup (factorySet k n)
variable (k : ℕ) (n : Bool → ℕ)

theorem counts : Fintype.card (Factory k n) = populationSize k n ∧
    (factorySet k n).card=k ∧ load (factoryPick k n)=n := by
  refine ⟨by simp [Factory,populationSize,add_assoc],?_,?_⟩
  · rw [factorySet,card_eq_sum_ones,sum_filter]
    simp [Factory,Fintype.sum_sum_type,factoryPick]
  funext a
  rw [load,card_eq_sum_ones,sum_filter]
  cases a <;> simp [Factory,Fintype.sum_sum_type,factoryPick]

theorem factoryMatrix (u b : ℕ) (m d : Mask) (X : ℕ) :
    atPower (factoryGroup k n) u b f m (factoryPick k n) v d X =
      matrixPower u b (populationSize k n) k n m f v d X := by
  have h : ∀ j, (factoryGroup k n j).live=true → factoryPick k n j=none := by
    intro j
    simp [factoryGroup,rootGroup,factorySet]
    split <;> simp_all [Status.live]
  rw [atPower,matrixPower,(counts k n).1]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [←mul_sum,factorySum f v _ _ u b h (rootFits _)]
  simp only [origin,(counts k n).1,(counts k n).2.1,(counts k n).2.2]
#print axioms factoryMatrix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
