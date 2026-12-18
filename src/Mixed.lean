import Runner
namespace Short2755.Primary.Grid.Join.CoverageSplit.Joint
open Shared RepairPool Finset
noncomputable section
set_option maxHeartbeats 12000000

def defect (x y z : ℚ) := relief (x+y+z) - relief (x+y) - relief (x+z) - relief (y+z)
    + relief x + relief y + relief z

theorem ordered {x y z : ℚ} (hx : 0 ≤ x) (xy : x ≤ y) (yz : y ≤ z) :
    0 ≤ defect x y z := by
  let c := 2*d .equal
  have hc : 0 ≤ c := by exact mul_nonneg (by norm_num) (repricing .equal).1.le
  have hy := hx.trans xy
  have hz := hy.trans yz
  have lo (w : ℚ) (h : w ≤ c) : relief w = 0 := by
    unfold relief; rw [max_eq_right (sub_nonpos.mpr h)]; norm_num
  have hi (w : ℚ) (h : c ≤ w) : relief w = (w-c)^2 := by
    unfold relief; rw [max_eq_left (sub_nonneg.mpr h)]
  unfold defect
  rcases le_total c z with a|a
  · rw [hi z a,hi (x+z) (by linarith),hi (y+z) (by linarith),hi (x+y+z) (by linarith)]
    rcases le_total c y with b|b
    · rw [hi y b,hi (x+y) (by linarith)]
      rcases le_total c x with e|e
      · rw [hi x e]; nlinarith
      · rw [lo x e]; nlinarith [mul_nonneg hx (sub_nonneg.mpr e)]
    rw [lo y b,lo x (xy.trans b)]
    rcases le_total c (x+y) with e|e
    · rw [hi (x+y) e]; nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr b)]
    · rw [lo (x+y) e]; nlinarith
  rw [lo z a,lo y (by linarith),lo x (by linarith)]
  rcases le_total c (x+y) with b|b
  · rw [hi (x+y) b,hi (x+z) (by linarith),hi (y+z) (by linarith),hi (x+y+z) (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ x+y-c by linarith) (show 0 ≤ c-y by linarith),
      mul_nonneg (show 0 ≤ x+z-c by linarith) (show 0 ≤ c-z by linarith),
      mul_nonneg (show 0 ≤ y+z-c by linarith) (show 0 ≤ c-x by linarith),
      mul_nonneg (show 0 ≤ c-y by linarith) (show 0 ≤ c-z by linarith)]
  rw [lo (x+y) b]
  rcases le_total c (x+z) with e|e
  · rw [hi (x+z) e,hi (y+z) (by linarith),hi (x+y+z) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr a)]
  rw [lo (x+z) e]
  rcases le_total c (y+z) with f|f
  · rw [hi (y+z) f,hi (x+y+z) (by linarith)]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr f)]
  rw [lo (y+z) f]; simp only [sub_zero,add_zero]; exact sq_nonneg _

theorem rot (x y z : ℚ) : defect x y z = defect y z x := by
  unfold defect; rw [show x+y+z=y+z+x by ring,add_comm x y,add_comm x z];ring
theorem swap (x y z : ℚ) : defect x y z = defect y x z := by
  unfold defect; rw [add_comm x y]; ring

theorem positive {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ defect x y z := by
  rcases le_total x y with a|a <;> rcases le_total y z with b|b
  · exact ordered hx a b
  · rcases le_total x z with e|e
    · rw [rot,swap,rot,rot]; exact ordered hx e b
    · rw [rot,rot]; exact ordered hz e a
  · rcases le_total x z with e|e
    · rw [swap]; exact ordered hy a e
    · rw [rot]; exact ordered hy b e
  · rw [rot,swap]; exact ordered hz b a

def discount (x y : ℚ) := relief (x+y) - relief x - relief y
def cost (x y : ℚ) := 2*x*y - discount x y

theorem split {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    cost x (y+z) ≤ cost x y + cost x z := by
  have h := positive hx hy hz
  unfold defect at h
  unfold cost discount
  rw [← add_assoc x y z]
  linarith only [h]

theorem partition {α : Type} (s : Finset α) (f : α → ℚ) (hf : ∀ i, 0 ≤ f i)
    {x : ℚ} (hx : 0 ≤ x) : cost x (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cost x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have z : relief 0 = 0 := by decide +kernel
    simp [cost,discount,z]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (split hx (hf i) (sum_nonneg fun k _ => hf k)).trans (add_le_add le_rfl ih)

def pairs {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℚ) :=
  ∑ i ∈ s, ∑ j ∈ s, if i = j then (0:ℚ) else cost (f i) (f j)

theorem insertPairs {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    {k : α} (hk : k ∉ s) : pairs (insert k s) f =
      pairs s f + 2 * ∑ j ∈ s, cost (f k) (f j) := by
  have symm (x y : ℚ) : cost x y = cost y x := by
    unfold cost discount; rw [add_comm x y]; ring
  unfold pairs
  simp only [sum_insert hk, if_true, zero_add,sum_add_distrib]
  have a : (∑ j ∈ s, if k = j then 0 else cost (f k) (f j)) = ∑ j ∈ s, cost (f k) (f j) :=
    sum_congr rfl fun j hj => if_neg (by rintro rfl; contradiction)
  have b : (∑ i ∈ s, if i = k then 0 else cost (f i) (f k)) = ∑ j ∈ s, cost (f k) (f j) := by
    apply sum_congr rfl
    intro i hi
    rw [if_neg (by rintro rfl; contradiction),symm]
  rw [a,b]; ring

theorem charge {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℚ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s, f i)^2 - relief (∑ i ∈ s, f i) -
      (∑ i ∈ s, ((f i)^2 - relief (f i))) ≤ pairs s f / 2 := by
  induction s using Finset.induction_on with
  | empty =>
    have z : relief 0 = 0 := by decide +kernel
    simp [pairs,z]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,insertPairs s f hi]
    have h := partition s f hf (hf i)
    unfold cost discount at *
    linarith only [ih,h]
#print axioms charge

theorem clippedEq {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cost x y = 2*clip x*clip y - relief (clip x + clip y) := by
  let c := 2*d .equal
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (repricing .equal).1.le
  have lo (w : ℚ) (h : w ≤ c) : relief w = 0 := by
    unfold relief; rw [max_eq_right (sub_nonpos.mpr h)]; norm_num
  have hi (w : ℚ) (h : c ≤ w) : relief w = (w-c)^2 := by
    unfold relief; rw [max_eq_left (sub_nonneg.mpr h)]
  unfold cost discount clip
  rcases le_total x c with a|a <;> rcases le_total y c with b|b
  · rw [min_eq_left a,min_eq_left b,lo x a,lo y b];ring
  · rw [min_eq_left a,min_eq_right b,lo x a,hi y b,hi (x+y) (by linarith),hi (x+c) (by linarith)]
    ring
  · rw [min_eq_right a,min_eq_left b,hi x a,lo y b,hi (x+y) (by linarith),hi (c+y) (by linarith)]
    ring
  · rw [min_eq_right a,min_eq_right b,hi x a,hi y b,hi (x+y) (by linarith),hi (c+c) (by linarith)]
    ring

theorem clipped {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cost x y / (4*d .equal) ≤ min (min (x*y/(2*d .equal)) x) (min y (2*d .equal)) := by
  have hd := (repricing .equal).1
  have z : 0 ≤ 2*d .equal := by positivity
  have h : cost x y ≤ 2*clip x*clip y := by
    rw [clippedEq hx hy]; exact sub_le_self _ (sq_nonneg _)
  have a : 0 ≤ clip x := le_min hx z
  have b : 0 ≤ clip y := le_min hy z
  have g : clip x ≤ x := min_le_left _ _
  have k : clip y ≤ y := min_le_left _ _
  have p : clip x ≤ 2*d .equal := min_le_right _ _
  have q : clip y ≤ 2*d .equal := min_le_right _ _
  apply le_min <;> apply le_min
  · rw [show x*y/(2*d .equal)=2*x*y/(4*d .equal) by field_simp; ring]
    exact div_le_div_of_nonneg_right (h.trans (by nlinarith [mul_le_mul g k b hx])) (by positivity)
  · rw [div_le_iff₀ (by positivity : 0 < 4*d .equal)]
    nlinarith only [h,mul_le_mul g q b hx]
  · rw [div_le_iff₀ (by positivity : 0 < 4*d .equal)]
    nlinarith only [h,mul_le_mul p k b z]
  · rw [div_le_iff₀ (by positivity : 0 < 4*d .equal)]
    nlinarith only [h,mul_le_mul p q b z]
#print axioms clipped
end
end Short2755.Primary.Grid.Join.CoverageSplit.Joint
