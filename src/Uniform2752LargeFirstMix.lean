import Uniform2752LargeFirstWord
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset
noncomputable section

structure Front where
  zero : ℚ
  mass : Fin 6 → ℚ
  zero0 : 0 ≤ zero
  mass0 : ∀ z, 0 ≤ mass z

namespace Front

def slot (b : Fin 11) (a : Fin 4) := 4*b.val+a.val

theorem collect_slot (t : ℕ) (ht : t < 44) (c : ℚ) (p : ℕ → ℚ) :
    (∑ b, ∑ a, (if t = slot b a then c else 0) * p (slot b a)) = c * p t := by
  let x : Fin 11 := ⟨t/4,by omega⟩
  let y : Fin 4 := ⟨t%4,by omega⟩
  have xy : t = slot x y := by unfold slot x y; simp only; omega
  rw [sum_eq_single x]
  · rw [sum_eq_single y]
    · rw [← xy,if_pos rfl]
    · intro a _ ha
      rw [if_neg (show t ≠ slot x a by unfold slot at *; intro h; apply ha; ext; omega),zero_mul]
    · simp
  · intro b _ hb
    apply sum_eq_zero
    intro a _
    rw [if_neg (show t ≠ slot b a by unfold slot at *; intro h; apply hb; ext; omega),zero_mul]
  · simp

def normal (v : Front) := v.zero + ∑ z : Fin 6, v.mass z / 2^(z.val+2)

def free (v : Front) (j t : ℕ) :=
  ∑ z : Fin 6, ∑ i ∈ range (z.val+1), if j+i+1 = t then v.mass z / 2^(i+1) else 0

def force (v : Front) (j t : ℕ) :=
  ∑ z : Fin 6, if j+z.val+1 = t then v.mass z / 2^(z.val+2) else 0

theorem normal0 (v : Front) : 0 ≤ v.normal :=
  add_nonneg v.zero0 (sum_nonneg fun z _ => div_nonneg (v.mass0 z) (by positivity))

theorem free0 (v : Front) (j t : ℕ) : 0 ≤ v.free j t :=
  sum_nonneg fun z _ => sum_nonneg fun i _ =>
    by split <;> first | exact le_rfl | exact div_nonneg (v.mass0 z) (by positivity)

theorem force0 (v : Front) (j t : ℕ) : 0 ≤ v.force j t :=
  sum_nonneg fun z _ => by split <;> first | exact le_rfl | exact div_nonneg (v.mass0 z) (by positivity)

def total (w p : ℕ → ℚ) := ∑ b, ∑ a, w (slot b a) * p (slot b a)

theorem total_sum {X : Type} (s : Finset X) (f : X → ℕ → ℚ) (p : ℕ → ℚ) :
    total (fun t => ∑ x ∈ s, f x t) p = ∑ x ∈ s, total (f x) p := by
  unfold total
  simp only [sum_mul]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]

theorem mix_eq (v : Front) (j : ℕ) (hj : j ≤ 35) (p : Change → ℚ) :
    v.normal * p .normal + total (v.free j) (fun t => p (.free t)) +
      total (v.force j) (fun t => p (.forced t)) =
    v.zero * p .normal + ∑ z : Fin 6, v.mass z * quote p (z.val+1) j := by
  unfold normal free force
  rw [add_mul,sum_mul,total_sum,total_sum,add_assoc,add_assoc,
    ← sum_add_distrib,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [total_sum,quote_eq]
  have h : ∀ i ∈ range (z.val+1), j+i+1 < 44 := by
    intro i hi
    rw [mem_range] at hi
    omega
  simp only [total]
  rw [collect_slot _ (by omega : j+z.val+1 < 44) _ (fun t => p (.forced t)),mul_add,mul_sum]
  rw [show j+(z.val+1) = j+z.val+1 by omega]
  have e : (∑ i ∈ range (z.val+1), ∑ b, ∑ a,
      (if j+i+1 = slot b a then v.mass z / 2^(i+1) else 0) * p (.free (slot b a))) =
      ∑ i ∈ range (z.val+1), v.mass z * (p (.free (j+i+1)) / 2^(i+1)) := by
    refine sum_congr rfl fun i hi => ?_
    rw [collect_slot _ (h i hi) _ (fun t => p (.free t))]
    ring
  rw [e]
  ring

theorem conserve (v : Front) (j : ℕ) (hj : j ≤ 35) :
    v.normal + (∑ b, ∑ a, v.free j (slot b a)) + (∑ b, ∑ a, v.force j (slot b a)) =
      v.zero + ∑ z, v.mass z := by
  simpa only [total,quote_one,mul_one] using v.mix_eq j hj (fun _ => 1)

theorem outside (v : Front) (j t : ℕ) (ht : t ≤ j ∨ j+6 < t) :
    v.free j t = 0 ∧ v.force j t = 0 := by
  constructor
  · refine sum_eq_zero fun z _ => sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    exact if_neg (by omega)
  · exact sum_eq_zero fun z _ => if_neg (by omega)

end Front

#print axioms Front.mix_eq
#print axioms Front.conserve
#print axioms Front.outside
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
