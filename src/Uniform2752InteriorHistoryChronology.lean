import Uniform2752InteriorBandWordCount
import Uniform2752InteriorBandArrivalLaw
import Mathlib

open scoped Classical
set_option autoImplicit false

/-! InteriorHistory2752 §7. A permutation of the extra arrivals
determines a date string and one permutation per date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
open Finset
noncomputable section
set_option maxHeartbeats 800000
variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev StringAt (m : ℕ) (D : Type) := Fin m → D

def ties (a : StringAt m D) := ∏ d, (Fintype.card {i // a i = d}).factorial

def withinDate (a : StringAt m D) (σ : Equiv.Perm (Fin m))
    (preserve : ∀ i, a (σ i) = a i) (d : D) : Equiv.Perm {i // a i = d} where
  toFun i := ⟨σ i.val,(preserve i.val).trans i.property⟩
  invFun i := ⟨σ.symm i.val,by
    have h := preserve (σ.symm i.val)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans i.property⟩
  left_inv i := Subtype.ext (σ.symm_apply_apply _)
  right_inv i := Subtype.ext (σ.apply_symm_apply _)

variable (p : StringAt m D → Equiv.Perm (Fin m))

def canonical (a : StringAt m D) : StringAt m D := a ∘ p a

def strings (a : StringAt m D) := univ.filter fun x => canonical p x = a

def Invariant := ∀ (x : StringAt m D) (σ : Equiv.Perm (Fin m)),
  canonical p (x ∘ σ) = canonical p x

theorem strings_lower (inv : Invariant p) (a : StringAt m D)
    (fixed : canonical p a = a) :
    m.factorial ≤ (strings p a).card * ties a := by
  let V := ∀ d, Equiv.Perm {i // a i = d}
  let τ (σ : Equiv.Perm (Fin m)) := (p (a ∘ σ)).trans σ
  have mem (σ : Equiv.Perm (Fin m)) : canonical p (a ∘ σ) = a :=
    (inv a σ).trans fixed
  have pres (σ : Equiv.Perm (Fin m)) : ∀ i, a (τ σ i) = a i :=
    fun i => congrFun (mem σ) i
  let key (σ : Equiv.Perm (Fin m)) : ↥(strings p a) × V :=
    (⟨a ∘ σ,mem_filter.mpr ⟨mem_univ _,mem σ⟩⟩,withinDate a (τ σ) (pres σ))
  have inj : Function.Injective key := by
    intro σ π eq
    have word : a ∘ σ = a ∘ π := congrArg (fun z => z.1.val) eq
    have same (i : Fin m) : τ σ i = τ π i :=
      congrArg (fun z : ↥(strings p a) × V => (z.2 (a i) ⟨i,rfl⟩).val) eq
    apply Equiv.ext
    intro j
    obtain ⟨i,rfl⟩ := (p (a ∘ σ)).surjective j
    have h := same i
    change σ (p (a ∘ σ) i) = π (p (a ∘ π) i) at h
    rwa [← word] at h
  have h := Fintype.card_le_of_injective key inj
  simpa only [V,ties,Fintype.card_prod,Fintype.card_coe,Fintype.card_pi,
    Fintype.card_perm,Fintype.card_fin] using h

#print axioms strings_lower
end

/-! Sum canonical arrival strings with their dated factorials before
using the all-strings bound. Only the sorting permutation is read. -/
noncomputable section
open Finset
set_option maxHeartbeats 800000
variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
variable (p : StringAt m D → Equiv.Perm (Fin m))

theorem canonical_sum (inv : Invariant p) (W : StringAt m D → ℚ) (nn : ∀ a, 0 ≤ W a) :
    (∑ a ∈ univ.image (canonical p), W a / ties a) ≤
      (∑ x, W (canonical p x)) / m.factorial := by
  have mem : ∀ x ∈ (univ : Finset (StringAt m D)), canonical p x ∈ univ.image (canonical p) :=
    fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to mem (fun x => W (canonical p x)),Finset.sum_div]
  refine sum_le_sum fun a ha => ?_
  have fixed : canonical p a = a := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact inv x (p x)
  have size : (m.factorial : ℚ) ≤ (strings p a).card * (ties a : ℚ) := by
    exact_mod_cast strings_lower p inv a fixed
  have pos : 0 < ties a := prod_pos fun _ _ => Nat.factorial_pos _
  have den : (0 : ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have eq : ∑ x ∈ strings p a, W (canonical p x) = (strings p a).card * W a := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => congrArg W (mem_filter.mp hx).2
  change W a / ties a ≤ (∑ x ∈ strings p a, W (canonical p x)) / m.factorial
  rw [eq,div_le_div_iff₀ (by exact_mod_cast pos : (0 : ℚ) < ties a) den]
  exact (mul_le_mul_of_nonneg_left size (nn a)).trans_eq (by ring)

theorem canonical_bill (inv : Invariant p) (price : D → ℚ) (c B : ℚ) (pos : 0 < B)
    (w : StringAt m D → ℚ) (nn : ∀ a, 0 ≤ w a)
    (symm : ∀ x, w (canonical p x) = w x) :
    (∑ a ∈ univ.image (canonical p),
      (w a * ∏ i, net (price (a i)) c i.val) / ties a) / (2*B)^m ≤
      (∑ x, w x * ∏ i, net (price (x (p x i))) c i.val) / divisor B m := by
  have h := canonical_sum p inv (fun a => w a * ∏ i, net (price (a i)) c i.val)
    (fun a => mul_nonneg (nn a) (prod_nonneg fun i _ => le_max_right _ _))
  simp only [symm] at h
  rw [divisor,mul_comm ((2*B)^m),← div_div]
  exact div_le_div_of_nonneg_right h (by positivity)

#print axioms canonical_sum
#print axioms canonical_bill
end

/-! Chronological sorting with ties, for the compulsory and ordinary
arrival laws. In either case only the extras enter the factorial. -/
noncomputable section
open Finset
set_option maxHeartbeats 800000
variable {D : Type} [LinearOrder D] {m : ℕ}

theorem sorted_le (x y : StringAt m D) (hx : Monotone x) (hy : Monotone y)
    (σ : Equiv.Perm (Fin m)) (eq : ∀ i, y (σ i) = x i) (i : Fin m) :
    y i ≤ x i := by
  by_contra! lt
  have sub : Iio i ⊂ Iic i := by
    refine ⟨fun j hj => mem_Iic.mpr (mem_Iio.mp hj).le,fun h => ?_⟩
    exact (lt_irrefl i) (mem_Iio.mp (h (mem_Iic.mpr le_rfl)))
  refine (card_lt_card sub).not_ge (card_le_card_of_injOn σ ?_ σ.injective.injOn)
  intro j hj
  refine mem_Iio.mpr (lt_of_not_ge fun bad => ?_)
  exact lt.not_ge ((hy bad).trans ((eq j).le.trans (hx (mem_Iic.mp hj))))

theorem chronology : Invariant (D := D) (m := m) Tuple.sort := by
  intro x σ
  let y := canonical Tuple.sort (x ∘ σ)
  let z := canonical Tuple.sort x
  have hy : Monotone y := Tuple.monotone_sort _
  have hz : Monotone z := Tuple.monotone_sort _
  let τ := ((Tuple.sort (x ∘ σ)).trans σ).trans (Tuple.sort x).symm
  have eq (i : Fin m) : z (τ i) = y i := by simp [y,z,canonical,τ]
  funext i
  exact le_antisymm (sorted_le z y hz hy τ.symm (fun j => by
    simpa only [Equiv.apply_symm_apply] using (eq (τ.symm j)).symm) i)
    (sorted_le y z hy hz τ eq i)

variable [Fintype D]

def orderedPrice (price : D → ℚ) (c B : ℚ) (w : StringAt m D → ℚ) :=
  (∑ a ∈ univ.image (canonical (D := D) (m := m) Tuple.sort),
    (w a * ∏ i, net (price (a i)) c i.val) / ties a) / (2*B)^m

theorem ordered_compulsory (price : D → ℚ) (P c B : ℚ)
    (cap : ∀ d, price d ≤ P) (pos : 0 < B)
    (w : StringAt m D → ℚ) (nn : ∀ a, 0 ≤ w a)
    (symm : ∀ x, w (canonical Tuple.sort x) = w x) :
    orderedPrice price c B w ≤
      ((∑ xs, w xs) / divisor B m) * ∏ i : Fin m, net P c i.val :=
  (canonical_bill Tuple.sort chronology price c B pos w nn symm).trans
    (compulsory price P c cap pos Tuple.sort w nn)

theorem ordered_ordinary (price : D → ℚ) (P c B : ℚ)
    (cap : ∀ d, price d ≤ P) (pos : 0 < B)
    (w : StringAt (m+1) D → ℚ) (nn : ∀ a, 0 ≤ w a)
    (symm : ∀ x, w (canonical Tuple.sort x) = w x) :
    orderedPrice price c B w ≤
      ∑ d, forced B w d * net (price d) c 0 / (2*B*(m+1)) * tail (n := m) P c :=
  (canonical_bill Tuple.sort chronology price c B pos w nn symm).trans
    (law_bound price P c cap pos Tuple.sort w nn)

#print axioms sorted_le
#print axioms chronology
#print axioms ordered_compulsory
#print axioms ordered_ordinary
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
