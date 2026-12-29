import Uniform2752LargeSweepGroup
import Uniform2752LargeSweepReuse

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {R : Finset X} {n : ℕ}
open scoped Classical

def pad (p : Fin n ≃ ↥R) (f : Fin n → Option X) (x : X) :=
  if h : x ∈ R then f (p.symm ⟨x,h⟩) else none

@[simp] theorem pad_at (p : Fin n ≃ ↥R) (f : Fin n → Option X) (i : Fin n) :
    pad p f (p i).val = f i := by simp [pad]

theorem pad_inj (p : Fin n ≃ ↥R) : Function.Injective (pad p) := by
  intro f g h
  funext i
  simpa using congrFun h (p i).val

theorem pad_some (p : Fin n ≃ ↥R) (f : Fin n → Option X) (x y : X)
    (h : pad p f y = some x) : ∃ i, (p i).val = y ∧ f i = some x := by
  unfold pad at h
  split at h
  next hy => exact ⟨p.symm ⟨y,hy⟩,by simp,h⟩
  next => contradiction

theorem pad_valid (p : Fin n ≃ ↥R) (f : Fin n → Option X)
    (A : Finset X) (E : X → X → Prop) (d : distinct f)
    (ok : ∀ i x, f i = some x → x ∈ A ∧ E x (p i).val) :
    admissible E A R (pad p f) := by
  constructor
  · intro y z x hy hz
    obtain ⟨i,rfl,hi⟩ := pad_some p f x y hy
    obtain ⟨j,rfl,hj⟩ := pad_some p f x z hz
    rw [d i j x hi hj]
  · intro y x hy
    obtain ⟨i,rfl,hi⟩ := pad_some p f x y hy
    exact ⟨(ok i x hi).1,(p i).property,(ok i x hi).2⟩

theorem charge_pad (p : Fin n ≃ ↥R) (f : Fin n → Option X) (b : X → ℚ) (e : X → X → ℚ) :
    charge b e R (pad p f) = ∏ i, choice b e (p i).val (f i) := by
  unfold charge
  rw [← prod_attach]
  exact (p.prod_comp (fun y => choice b e y.val (pad p f y.val))).symm.trans
    (prod_congr rfl fun i _ => by rw [pad_at])
variable {S L : Type} [Fintype L]

/-- The reuse recursion can start with all sources available. Sources
outside A and ineligible edges must then have zero excess. -/
theorem matchTotal_direct (v : Fin n → Contact S L X) (p : Fin n ≃ ↥R)
    (A B : Finset X) (E : X → X → Prop) (b : X → ℚ) (e : X → X → ℚ)
    (hb : ∀ x, 0 ≤ b x) (he : ∀ x y, 0 ≤ e x y)
    (base : ∀ i, (v i).base ≤ b (p i).val)
    (edge : ∀ i x, x ∈ B → (v i).excess x ≤ e x (p i).val)
    (eligible : ∀ i x, x ∈ B → (v i).excess x ≠ 0 → x ∈ A ∧ E x (p i).val) :
    matchTotal v B ≤ direct E b e A R := by
  let P := fun f : Fin n → Option X => ∏ i, unitPrice (v i) (f i)
  let F := univ.filter (partialMatching B : (Fin n → Option X) → Prop)
  let T := F.filter (fun f => P f ≠ 0)
  have legal (f) (hf : f ∈ T) : partialMatching B f :=
    (mem_filter.mp (mem_filter.mp hf).1).2
  have sub : T.image (pad p) ⊆ family E A R := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    refine mem_filter.mpr ⟨mem_univ _,pad_valid p f A E (legal f hf).1 ?_⟩
    intro i x hx
    apply eligible i x ((legal f hf).2 i x hx)
    intro hz
    exact (mem_filter.mp hf).2 (prod_eq_zero (mem_univ i) (by rw [hx,unitPrice,hz]))
  calc
    _ = ∑ f ∈ F, P f := by unfold matchTotal F P; rw [sum_filter]
    _ = ∑ f ∈ T, P f := by
      symm
      refine sum_subset (filter_subset _ _) fun f hf hn => ?_
      exact Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hf,h⟩)
    _ ≤ ∑ g ∈ T.image (pad p), charge b e R g := by
      rw [sum_image (pad_inj p).injOn]
      refine sum_le_sum fun f hf => ?_
      rw [charge_pad]
      refine prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
      · cases f i with
        | none => exact (v i).hb
        | some x => exact (v i).he x
      · cases hx : f i with
        | none => exact base i
        | some x => exact edge i x ((legal f hf).2 i x hx)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun g _ _ => charge_nonneg hb he R g

#print axioms matchTotal_direct
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
