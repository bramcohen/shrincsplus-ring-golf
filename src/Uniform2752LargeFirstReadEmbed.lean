import Uniform2752LargeSweepGroup

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1000000

section
variable {X Y : Type} (i : X ↪ Y)

def renameChoice (i : X ↪ Y) (f : X → Option X) (y : Y) : Option Y :=
  letI := Classical.propDecidable (∃ x, i x = y)
  if h : ∃ x, i x = y then (f h.choose).map i else none

theorem rename_at (f : X → Option X) (x : X) :
    renameChoice i f (i x) = (f x).map i := by
  have h : ∃ u, i u = i x := ⟨x,rfl⟩
  rw [renameChoice,dif_pos h,i.injective h.choose_spec]

theorem rename_some {f : X → Option X} {y v : Y} (h : renameChoice i f y = some v) :
    ∃ x u, y = i x ∧ v = i u ∧ f x = some u := by
  unfold renameChoice at h
  split at h
  next e =>
    obtain ⟨u,hu,eq⟩ := Option.map_eq_some_iff.mp h
    exact ⟨e.choose,u,e.choose_spec.symm,eq.symm,hu⟩
  contradiction

theorem rename_injective : Function.Injective (renameChoice i) := by
  intro f g equal
  funext x
  have h := congrFun equal (i x)
  rw [rename_at,rename_at] at h
  cases hf : f x <;> cases hg : g x <;> simp [hf,hg,i.injective.eq_iff] at h ⊢
  exact h

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (E : X → X → Prop) (F : Y → Y → Prop) (A : Finset X) (B : Finset Y)
    (tail : ∀ x ∈ A, i x ∈ B) (edge : ∀ x ∈ A, ∀ z, E x z → F (i x) (i z))

include tail edge in
theorem rename_family (f : X → Option X) (mem : f ∈ family E A univ) :
    renameChoice i f ∈ family F B (univ.image i) := by
  obtain ⟨dist,good⟩ := (mem_filter.mp mem).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro y z v hy hz
    obtain ⟨a,x,rfl,rfl,ha⟩ := rename_some i hy
    obtain ⟨b,u,rfl,eq,hb⟩ := rename_some i hz
    have xu := i.injective eq
    subst u
    exact congrArg i (dist _ _ _ ha hb)
  intro y v h
  obtain ⟨z,x,rfl,rfl,hz⟩ := rename_some i h
  obtain ⟨hx,_,hez⟩ := good _ _ hz
  exact ⟨tail x hx,mem_image_of_mem _ (mem_univ _),edge x hx z hez⟩
end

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

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
