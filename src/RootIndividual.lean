import RootJoint
namespace Short2755.Primary.RootIndividual
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootBudget
open Grid.Join.CoverageSplit.Ledger
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

def charge (m s t : ℚ) := (1-t)*m + t^2/(4*d .equal)*s
def tilt (m s : ℚ) := if s ≤ 2*d .equal*m then 1 else 2*d .equal*m/s
def best (m s : ℚ) := charge m s (tilt m s)

theorem admissible (m s : ℚ) (hm : 0 ≤ m) : tilt m s ≤ 1 := by
  have hd := (repricing .equal).1
  unfold tilt
  split
  · exact le_rfl
  · rename_i h
    exact (div_le_one (lt_of_le_of_lt (by positivity) (lt_of_not_ge h))).mpr (lt_of_not_ge h).le

theorem minimizes {m s t : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s) (ht : t ≤ 1) :
    best m s ≤ charge m s t := by
  have hd := (repricing .equal).1
  unfold best tilt charge
  split
  · rename_i h
    field_simp
    nlinarith only [mul_nonneg hs (sq_nonneg (1-t)),
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]
  · rename_i h
    have hp : 0 < s := lt_of_le_of_lt (by positivity) (lt_of_not_ge h : 2*d .equal*m < s)
    field_simp
    nlinarith only [sq_nonneg (s*t-2*d .equal*m)]

variable {A : Type} [Fintype A]
theorem trial (x : A → ℚ) (hx : ∀ a, 0 ≤ x a)
    {m s t : ℚ} (hm : umean A x ≤ m) (hs : umean A (fun a => (x a)^2) ≤ s)
    (ht : t ≤ 1) : umean A (fun a => price (x a)) ≤ charge m s t := by
  have hd := (repricing .equal).1
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht))
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ t^2/(4*d .equal) by positivity)))
  rw [←umean_mul_left,←umean_mul_left,←umean_add]
  apply umean_mono
  intro a
  apply (optimal (mul_le_of_le_one_left (hx a) ht)).trans
  exact le_of_eq (by ring)

theorem moment (x : A → ℚ) (hx : ∀ a, 0 ≤ x a)
    {m s : ℚ} (hm : umean A x ≤ m) (hs : umean A (fun a => (x a)^2) ≤ s) :
    umean A (fun a => price (x a)) ≤ best m s :=
  trial x hx hm hs (admissible _ _ ((umean_nonneg hx).trans hm))

#print axioms moment
end
end Short2755.Primary.RootIndividual
namespace Short2755.Primary.RootIndividual
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootBudget
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {A I : Type} [Fintype A] [DecidableEq I]

def first (s : Finset I) (g : I → A → ℚ) := ∑ i ∈ s, mu g i
def second (s : Finset I) (g : I → A → ℚ) :=
  (∑ i ∈ s, umean A (fun a => (g i a)^2)) +
  (first s g)^2 - ∑ i ∈ s, (mu g i)^2

theorem second_le (s : Finset I) (g : I → A → ℚ)
    (joint : ∀ i j, i ≠ j → umean A (fun a => g i a * g j a) ≤ mu g i * mu g j) :
    umean A (fun a => (∑ i ∈ s, g i a)^2) ≤ second s g := by
  induction s using Finset.induction_on with
  | empty => simp [umean,second,first]
  | @insert i s hi ih =>
    have cross : umean A (fun a => g i a * ∑ j ∈ s, g j a) ≤ mu g i * first s g := by
      unfold first
      simp only [mul_sum,umean_sum]
      apply sum_le_sum
      intro j hj
      exact joint i j (by rintro rfl; contradiction)
    have add (x y : ℚ) : (x+y)^2 = x^2 + 2*(x*y) + y^2 := by ring
    simp only [sum_insert hi]
    conv_lhs =>
      arg 2
      ext a
      rw [add]
    rw [umean_add,umean_add,umean_mul_left]
    unfold second first at *
    simp only [sum_insert hi]
    linarith only [cross,ih]

def adjusted (s : Finset I) (f g : I → A → ℚ) :=
  first s f - first s g + best (first s g) (second s g)

theorem pooled (s : Finset I) (f g : I → A → ℚ)
    (nn : ∀ i a, 0 ≤ g i a) (le : ∀ i a, g i a ≤ f i a)
    (joint : ∀ i j, i ≠ j → umean A (fun a => g i a * g j a) ≤ mu g i * mu g j) :
    RootBudget.cost s f ≤ adjusted s f g := by
  have h := moment (fun a => ∑ i ∈ s, g i a) (fun a => sum_nonneg fun i _ => nn i a)
    (show umean A (fun a => ∑ i ∈ s, g i a) ≤ first s g by rw [umean_sum]; exact le_rfl)
    (second_le s g joint)
  have aux (a : A) : price (∑ i ∈ s, f i a) + ∑ i ∈ s, g i a ≤
      (∑ i ∈ s, f i a) + price (∑ i ∈ s, g i a) := by
    have e := Flex.fullIncrement (x:=∑ i ∈ s, g i a)
      (sub_nonneg.mpr (sum_le_sum (s:=s) fun i _ => le i a))
    rw [add_sub_cancel] at e
    linarith only [e]
  have y := umean_mono aux
  rw [umean_add,umean_add,umean_sum,umean_sum] at y
  change RootBudget.cost s f + first s g ≤ first s f + _ at y
  unfold adjusted
  linarith only [h,y]

#print axioms second_le
#print axioms pooled
end
end Short2755.Primary.RootIndividual
namespace Short2755.Primary.RootIndividual
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootBudget
noncomputable section
set_option maxHeartbeats 5000000

theorem smaller {m s : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s) :
    best m s ≤ min m (s/(4*d .equal)) := by
  apply le_min
  · apply (minimizes hm hs (show (0:ℚ) ≤ 1 by norm_num)).trans
    unfold charge
    exact le_of_eq (by ring)
  · apply (minimizes hm hs (le_refl 1)).trans
    unfold charge
    exact le_of_eq (by ring)

theorem guard_compare {p q z : ℚ} (hz : 0 ≤ z) (hq : 0 ≤ q) (hp : q ≤ p) :
    best (z*p) (z^2*q) ≤ p * price z := by
  have hd := (repricing .equal).1
  have h := hq.trans hp
  rcases eq_or_lt_of_le hz with he|hz
  · subst z
    have e : price 0 = 0 := by decide +kernel
    simpa [e] using ((smaller (mul_nonneg (le_refl (0:ℚ)) h)
      (mul_nonneg (sq_nonneg (0:ℚ)) hq)).trans (min_le_left _ _))
  have ht : clip z / z ≤ 1 := (div_le_one hz).mpr (min_le_left _ _)
  apply (minimizes (mul_nonneg hz.le h) (mul_nonneg (sq_nonneg z) hq) ht).trans
  unfold charge price
  have hh : 0 ≤ (clip z / z)^2/(4*d .equal) := by positivity
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (sq_nonneg z)) hh)).trans
  apply le_of_eq
  field_simp

variable {A I : Type} [Fintype A] [DecidableEq I]
theorem rescale_compare (s : Finset I) (f g : I → A → ℚ) (nn : ∀ i a, 0 ≤ g i a)
    (joint : ∀ i j, i ≠ j → umean A (fun a => g i a * g j a) ≤ mu g i * mu g j) :
    adjusted s f g ≤ min (first s f) (first s f - first s g + second s g/(4*d .equal)) := by
  have hm : 0 ≤ first s g := sum_nonneg fun i _ => umean_nonneg (nn i)
  have hs : 0 ≤ second s g := (umean_nonneg fun a => sq_nonneg _).trans (second_le s g joint)
  unfold adjusted
  apply le_min
  · linarith only [(smaller hm hs).trans (min_le_left _ _)]
  · exact add_le_add le_rfl ((smaller hm hs).trans (min_le_right _ _))

#print axioms guard_compare
#print axioms rescale_compare
end
end Short2755.Primary.RootIndividual
namespace Short2755.Primary.RootIndividual
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootBudget
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

abbrev Rule := ∀ i : Fin 31, (Terminal.split i).B → Fin 512 → ℚ → ℚ
def Valid (r : Rule) := ∀ i b j x, 0 ≤ x → 0 ≤ r i b j x ∧ r i b j x ≤ x
def localCharge (r : Rule) (i : Fin 31) :=
  umean (Terminal.split i).B (fun b => adjusted univ (fundsAt (Terminal.split i) b)
    (fun j a => r i b j (fundsAt (Terminal.split i) b j a)))

theorem row_le (r : Rule) (h : Valid r) (i : Fin 31) :
    umean (Hist i) (fun H => price (obs i H)) ≤ localCharge r i := by
  let s := Terminal.split i
  have e : umean (Hist i) (fun H => price (obs i H)) =
      umean (s.B × s.A) (fun x => price (obs i (s.unpack.symm x))) := by
    unfold umean
    rw [s.unpack.symm.sum_comp (fun H => price (obs i H)),Fintype.card_congr s.unpack.symm]
  rw [e,umean_prod]
  apply umean_mono
  intro b
  have hv (j : Fin 512) (a : s.A) := h i b j (fundsAt s b j a) (groupNN _ _ _)
  have k := pooled univ (fundsAt s b) (fun j a => r i b j (fundsAt s b j a))
    (fun j a => (hv j a).1) (fun j a => (hv j a).2)
    (fun j k ne => (Terminal.joint i b j k ne (r i b j) (r i b k)).le)
  simpa only [RootBudget.cost,fundsAt,partition] using k

theorem total_le (w : Row) (r : Rule) (h : Valid r) :
    Grid.Join.CoverageSplit.Ledger.total w price ≤ ∑ i, Cells.weight w i * localCharge r i :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row_le r h i) (Cells.nonneg w i)

def trimmed : Rule := fun _ _ _ => clip
theorem trimmed_valid : Valid trimmed := by
  have hd := (repricing .equal).1
  intro i b j x hx
  exact ⟨le_min hx (by positivity), min_le_left _ _⟩

def viaMoments : Rule := fun i b j x =>
  let f := fundsAt (Terminal.split i) b j
  tilt (umean _ f) (umean _ (fun a => (f a)^2)) * x

theorem moments_valid : Valid viaMoments := by
  have hd := (repricing .equal).1
  intro i b j x hx
  let f := fundsAt (Terminal.split i) b j
  have hm : 0 ≤ umean _ f := umean_nonneg (fun a => groupNN _ _ _)
  have hs : 0 ≤ umean _ (fun a => (f a)^2) := umean_nonneg (fun a => sq_nonneg _)
  constructor
  · have ht {m s : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s) : 0 ≤ tilt m s := by
      unfold tilt
      split <;> positivity
    exact mul_nonneg (ht hm hs) hx
  · exact mul_le_of_le_one_left hx (admissible _ _ hm)

#print axioms total_le
#print axioms trimmed_valid
#print axioms moments_valid
end
end Short2755.Primary.RootIndividual
