import Uniform2752InteriorHistorySort
import Mathlib

/-! Chronological sorting with ties, for the compulsory and ordinary
arrival laws. In either case only the extras enter the factorial. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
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
