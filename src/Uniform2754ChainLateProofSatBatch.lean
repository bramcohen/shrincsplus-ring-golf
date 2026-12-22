import Uniform2754ChainLateProofDpDirectGridRead
namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/-- The carry check may use a different bound for every output lane. -/
theorem localCross {X Y : Type} [Fintype X] [Fintype Y] (R : ℕ)
    (x : X → ℕ) (y : Y → ℕ) (dx : X → ℕ) (dy : Y → ℕ)
    (pos : 0 < R) (room : ∀ k, (∑ j, ∑ i, if dx i + dy j = k then x i * y j else 0) < R)
    (n : ℕ) :
    unpack R (pack R x dx * pack R y dy) n =
      ∑ j, ∑ i, if dx i + dy j = n then x i * y j else 0 := by
  classical
  let w := fun p : Y × X => x p.2 * y p.1
  let d := fun p : Y × X => dx p.2 + dy p.1
  have eq : pack R x dx * pack R y dy = pack R w d := by
    unfold pack
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by simp only [w,d,pow_add]; ring
  let len := n + 1 + ∑ p, d p
  have all : ∀ p ∈ univ, d p ∈ range len := by
    intro p hp
    have z := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hp
    exact mem_range.mpr (by unfold len; omega)
  have repr : pack R w d = encode R len (atDegree w d) := by
    rw [pack, ← sum_fiberwise_of_maps_to all, encode]
    refine sum_congr rfl fun k _ => ?_
    rw [atDegree, sum_mul]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  have form (k : ℕ) : atDegree w d k =
      ∑ j, ∑ i, if dx i + dy j = k then x i * y j else 0 := by
    rw [atDegree, sum_filter, Fintype.sum_prod_type]
  rw [eq, repr, ← form]
  refine extract R pos len _ ?_ _ (by unfold len; omega)
  intro k _
  rw [form]
  exact room k

variable {G L R cap : ℕ} {X : Type} [Fintype X]

def adjacent (G L k : ℕ) :=
  (univ : Finset (Fin G)).filter fun g => g.val * L ≤ k ∧ k < g.val * L + L + L

theorem adjacentSize (G L k : ℕ) (hl : 0 < L) : (adjacent G L k).card ≤ 2 := by
  have sub : (adjacent G L k).image Fin.val ⊆ ({k/L-1,k/L} : Finset ℕ) := by
    intro i hi
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hi
    obtain ⟨lo,hi⟩ := (mem_filter.mp hg).2
    have a := (Nat.le_div_iff_mul_le hl).mpr lo
    have b : k/L < g.val+2 := (Nat.div_lt_iff_lt_mul hl).mpr (by rw [Nat.add_mul,two_mul];omega)
    simp only [mem_insert,mem_singleton]
    omega
  have card := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective] at card
  exact card.trans ((card_insert_le ..).trans (by simp))

theorem roomForRows (x : X → ℕ) (dx : X → ℕ) (w : Fin G → Fin L → ℕ)
    (hl : 0 < L) (fit : ∀ i, dx i < L) (unique : Function.Injective dx)
    (hv : ∀ i, x i ≤ cap) (small : ∀ g, 2*cap*(∑ j, w g j) < R) (pos : 0 < R)
    (k : ℕ) : (∑ p : Fin G × Fin L, ∑ i, if dx i + groupIndex p = k then
      x i * w p.1 p.2 else 0) < R := by
  classical
  rw [Fintype.sum_prod_type]
  let t := fun g : Fin G => ∑ j : Fin L, ∑ i, if dx i + groupIndex (g,j) = k then x i * w g j else 0
  change (∑ g, t g) < R
  have sub : (∑ g, t g) = ∑ g ∈ adjacent G L k, t g := by
    symm
    apply sum_subset (subset_univ _)
    intro g _ ng
    simp only [adjacent,mem_filter,mem_univ,true_and] at ng
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro i _
    exact if_neg (by simp only [groupIndex]; have := fit i; omega)
  rw [sub]
  have bound (g : Fin G) : t g ≤ cap * (∑ j, w g j) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    by_cases ex : ∃ i, dx i + groupIndex (g,j) = k
    · obtain ⟨i, hi⟩ := ex
      rw [sum_eq_single i]
      · rw [if_pos hi]
        exact Nat.mul_le_mul_right _ (hv i)
      · intro q _ hq
        exact if_neg fun e => hq (unique (Nat.add_right_cancel (e.trans hi.symm)))
      simp
    push Not at ex
    simp [ex]
  have a : 2 * (∑ g ∈ adjacent G L k, t g) ≤ ∑ _g ∈ adjacent G L k, (R-1) := by
    rw [mul_sum]
    apply sum_le_sum
    intro g _
    have z := Nat.mul_le_mul_left 2 (bound g)
    have y := small g
    rw [Nat.mul_assoc] at y
    omega
  rw [sum_const,smul_eq_mul] at a
  have := a.trans (Nat.mul_le_mul_right (R-1) (adjacentSize G L k hl))
  omega

theorem batchMiddle (x : X → ℕ) (dx : X → ℕ) (w : Fin G → Fin L → ℕ)
    (hl : 0 < L) (fit : ∀ i, dx i < L) (unique : Function.Injective dx)
    (hv : ∀ i, x i ≤ cap) (small : ∀ g, 2*cap*(∑ j, w g j) < R) (pos : 0 < R)
    (g : Fin G) :
    unpack R (pack R x dx * bundle R w) (g.val*L+(L-1)) =
      unpack R (pack R x dx * pack R (w g) Fin.val) (L-1) := by
  let y := fun p : Fin G × Fin L => w p.1 p.2
  have e : bundle R w = pack R y groupIndex := by
    rw [pack,Fintype.sum_prod_type]; rfl
  rw [e, localCross R x y dx groupIndex pos (roomForRows x dx w hl fit unique hv small pos),
    recoverCross R x (w g) dx Fin.val unique hv
      (by have h := small g; rw [Nat.mul_assoc] at h; omega),
    Fintype.sum_prod_type,sum_eq_single g]
  · simp only [y,groupIndex,show ∀ i (j : Fin L),
        dx i + (g.val*L+j.val) = g.val*L+(L-1) ↔ dx i+j.val=L-1 by intros;omega]
  · intro h _ he
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro i _
    apply if_neg
    simp only [groupIndex]
    have := fit i
    rcases lt_or_gt_of_ne (show h.val ≠ g.val from fun v => he (Fin.ext v)) with a|a
    · have b := Nat.mul_le_mul_right L (Nat.succ_le_of_lt a)
      rw [Nat.succ_mul] at b
      omega
    have b := Nat.mul_le_mul_right L (Nat.succ_le_of_lt a)
    rw [Nat.succ_mul] at b
    omega
  simp

#print axioms batchMiddle
end Uniform2754.DirectKernel
