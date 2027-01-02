import Uniform2752LargeFirstReadRename

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (i : X ↪ Y) (E : X → X → Prop) (F : Y → Y → Prop) (A : Finset X) (B : Finset Y)
    (b : X → ℚ) (d : X → X → ℚ) (p : Y → ℚ) (e : Y → Y → ℚ)
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x z, 0 ≤ d x z)
    (hp : ∀ y, 0 ≤ p y) (he : ∀ y v, 0 ≤ e y v)
    (tail : ∀ x ∈ A, i x ∈ B) (edge : ∀ x ∈ A, ∀ z, E x z → F (i x) (i z))
    (base : ∀ x, b x ≤ p (i x)) (pay : ∀ x ∈ A, ∀ z, E x z → d x z ≤ e (i x) (i z))

include hb hd base pay in
theorem rename_charge (f : X → Option X) (mem : f ∈ family E A univ) :
    charge b d univ f ≤ charge p e (univ.image i) (renameChoice i f) := by
  unfold charge
  rw [prod_image i.injective.injOn]
  apply prod_le_prod
  · intro z _
    cases f z
    · exact hb z
    · exact hd _ z
  intro z _
  rw [rename_at]
  cases hz : f z with
  | none => exact base z
  | some x =>
    obtain ⟨hx,_,ex⟩ := (mem_filter.mp mem).2.2 z x hz
    exact pay x hx z ex

include hb hd hp he tail edge base pay in
theorem direct_embed :
    direct E b d A univ ≤ direct F p e B (univ.image i) := by
  unfold direct
  calc
    _ ≤ ∑ f ∈ family E A univ, charge p e (univ.image i) (renameChoice i f) :=
      sum_le_sum (rename_charge i E A b d p e hb hd base pay)
    _ = ∑ g ∈ (family E A univ).image (renameChoice i), charge p e (univ.image i) g :=
      (sum_image (rename_injective i).injOn).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro g hg
        obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
        exact rename_family i E F A B tail edge f hf
      exact fun _ _ _ => charge_nonneg hp he _ _

#print axioms direct_embed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
