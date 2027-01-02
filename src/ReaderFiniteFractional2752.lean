import ReaderFiniteExchange2752

/-! A fractional bound for the minimum loss. See ReaderSevenFractional2752.md. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior.FiniteCore
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {I K W : Type} [Fintype W]
    (A : Finset I) (edge : I → K → W → Prop) (m : I → ℚ)
    (U : K → W → Prop)

def charge (i : I) (k : K) : ℚ :=
  ∑ v ∈ univ.filter (U k),
    if hit edge U i ∧ ¬ hit edge (withoutWord U k v) i then m i else 0

def price (k : K) : ℚ := ∑ i ∈ A, charge edge m U i k

theorem price_eq (k : K) :
    price A edge m U k = ∑ v ∈ univ.filter (U k), damage A edge m U k v := by
  unfold price charge damage
  rw [sum_comm]

theorem price_nn (nn : ∀ i ∈ A, 0 ≤ m i) (k : K) : 0 ≤ price A edge m U k := by
  unfold price charge
  refine sum_nonneg fun i hi => sum_nonneg fun v _ => ?_
  split
  · exact nn i hi
  · exact le_rfl

theorem prices_le_saved (nn : ∀ i ∈ A, 0 ≤ m i) (J : Finset K) :
    ∑ k ∈ J, price A edge m U k ≤ saved A edge m U := by
  unfold price saved
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  by_cases h : hit edge U i
  · rw [if_pos h]
    obtain ⟨l,x,e,selected⟩ := h
    have pos := nn i hi
    apply le_trans (b := ∑ k ∈ J, if l = k then m i else 0)
    · refine sum_le_sum fun k _ => ?_
      unfold charge
      by_cases hk : l = k
      · rw [if_pos hk]
        apply le_trans (b := ∑ v ∈ univ.filter (U k), if x = v then m i else 0)
        · refine sum_le_sum fun v _ => ?_
          by_cases eq : x = v
          · rw [if_pos eq]
            split
            · exact le_rfl
            · exact pos
          · have keep : hit edge (withoutWord U k v) i := ⟨l,x,e,selected,fun _ => eq⟩
            simp [keep,eq]
        · rw [sum_ite_eq _ x (fun _ => m i)]
          split
          · exact le_rfl
          · exact pos
      · rw [if_neg hk]
        apply le_of_eq
        refine sum_eq_zero fun v _ => ?_
        have keep : hit edge (withoutWord U k v) i :=
          ⟨l,x,e,selected,fun eq => (hk eq).elim⟩
        simp [keep]
    · rw [sum_ite_eq J l (fun _ => m i)]
      split
      · exact le_rfl
      · exact pos
  · simp [charge,h]

variable (n : ℕ)

theorem price_bound (nn : ∀ i ∈ A, 0 ≤ m i) (ok : fits (fun _ => (n : ℚ)) U)
    (best : ∀ V, fits (fun _ => (n : ℚ)) V → loss A edge m U ≤ loss A edge m V)
    (k : K) (w : W) :
    (n : ℚ) * gain A edge m U k w ≤ price A edge m U k := by
  let cap := fun _ : K => (n : ℚ)
  have count : (univ.filter (U k)).card ≤ n := Nat.cast_le.mp (ok k)
  rcases count.eq_or_lt with full | spare
  · rw [price_eq,← full,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun v hv =>
      gain_le_damage A edge cap m U nn ok best k w v (mem_filter.mp hv).2
  · have room : (((univ.filter (U k)).card + 1 : ℕ) : ℚ) ≤ cap k := Nat.cast_le.mpr spare
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
      (gain_nonpos_of_room A edge cap m U nn ok best k w room)) (price_nn A edge m U nn k)

variable (J : Finset K) (r : K → W → ℚ)

def incident (i : I) : ℚ :=
  ∑ k ∈ J, ∑ w, if edge i k w then r k w else 0

def deficit : ℚ :=
  ∑ i ∈ A, m i * max 0 (1 - incident edge J r i)

theorem loss_le_deficit (nn : ∀ i ∈ A, 0 ≤ m i) :
    loss A edge m U ≤ deficit A edge m J r +
      ∑ k ∈ J, ∑ w, r k w * gain A edge m U k w := by
  let term := fun k w i => r k w * (if ¬ hit edge U i ∧ edge i k w then m i else 0)
  have rearrange : (∑ k ∈ J, ∑ w, r k w * gain A edge m U k w) =
      ∑ i ∈ A, ∑ k ∈ J, ∑ w, term k w i := by
    unfold gain
    simp only [mul_sum]
    rw [sum_comm (s := A) (t := J)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [rearrange]
  unfold loss deficit
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have pos := nn i hi
  by_cases h : hit edge U i
  · simp only [if_pos h,term,h,not_true_eq_false,false_and,if_false,mul_zero,sum_const_zero,
      add_zero]
    exact mul_nonneg pos (le_max_left _ _)
  · rw [if_neg h]
    have total : (∑ k ∈ J, ∑ w, term k w i) = m i * incident edge J r i := by
      unfold incident
      simp only [mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun w _ => ?_
      by_cases e : edge i k w <;> simp [term,h,e,mul_comm]
    rw [total,← mul_add]
    apply le_mul_of_one_le_right pos
    exact sub_le_iff_le_add.mp (le_max_right _ _)

theorem fractional_bound (nn : ∀ i ∈ A, 0 ≤ m i) (positive : 0 < n)
    (ok : fits (fun _ => (n : ℚ)) U)
    (best : ∀ V, fits (fun _ => (n : ℚ)) V → loss A edge m U ≤ loss A edge m V)
    (δ : ℚ) (hn : 0 ≤ δ) (valid : ∀ k ∈ J, ∀ w, 0 ≤ r k w)
    (rows : ∀ k ∈ J, ∑ w, r k w ≤ n * δ) :
    (1 + δ) * loss A edge m U ≤ deficit A edge m J r + δ * ∑ i ∈ A, m i := by
  have row (k : K) (hk : k ∈ J) :
      (∑ w, r k w * gain A edge m U k w) ≤ δ * price A edge m U k := by
    refine le_of_mul_le_mul_left ?_ (show 0 < (n : ℚ) by exact_mod_cast positive)
    calc
      _ = ∑ w, r k w * ((n : ℚ) * gain A edge m U k w) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ ≤ ∑ w, r k w * price A edge m U k := sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (price_bound A edge m U n nn ok best k w) (valid k hk w)
      _ = (∑ w, r k w) * price A edge m U k := (sum_mul _ _ _).symm
      _ ≤ (n * δ) * price A edge m U k :=
        mul_le_mul_of_nonneg_right (rows k hk) (price_nn A edge m U nn k)
      _ = _ := mul_assoc _ _ _
  have chargeBound : (∑ k ∈ J, ∑ w, r k w * gain A edge m U k w) ≤
      δ * saved A edge m U := by
    refine (sum_le_sum row).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (prices_le_saved A edge m U nn J) hn
  have total : (∑ i ∈ A, m i) = loss A edge m U + saved A edge m U := by
    unfold loss saved
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : hit edge U i <;> simp [h]
  have bound : loss A edge m U ≤ deficit A edge m J r + δ * saved A edge m U :=
    (loss_le_deficit A edge m U J r nn).trans (add_le_add le_rfl chargeBound)
  rw [total, add_mul, one_mul, mul_add]
  linarith only [bound]

#print axioms prices_le_saved
#print axioms price_bound
#print axioms loss_le_deficit
#print axioms fractional_bound
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior.FiniteCore
