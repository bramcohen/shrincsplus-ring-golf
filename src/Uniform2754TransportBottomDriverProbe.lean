import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Uniform2754TransportJoint
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace Uniform2754.Menu.Transport.Probe
open Finset Fintype
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option exponentiation.threshold 550
variable {D : Type} [Fintype D] [DecidableEq D] (E : D → Finset Label)
    (small : ∀ i, (E i).card ≤ 24)

def atom (i : D) (v : Label) := mass v / norm (E i)
def weight (x : D → Label) := ∏ i, atom E i (x i)
def ceiling : ℚ := m / (1 - 24*m)

include small in
omit [Fintype D] [DecidableEq D] in
theorem limits (i : D) (v : Label) : 0 ≤ atom E i v ∧ atom E i v ≤ ceiling := by
  have hp := (Menu.charge (small i) v).1
  have h : 0 ≤ mass v := div_nonneg (Nat.cast_nonneg _) (by decide +kernel)
  exact ⟨div_nonneg h hp.le, (div_le_div_of_nonneg_right (mass_le v) hp.le).trans
    (div_le_div_of_nonneg_left exact_limits.1 (sub_pos.mpr exact_limits.2.1) (norm_le (small i)))⟩

include small in
omit [Fintype D] [DecidableEq D] in
theorem sum_atom (i : D) : (∑ v ∈ allowed E i, atom E i v) = 1 := by
  unfold atom
  rw [← sum_div]
  exact div_self (Menu.charge (small i) (0,0)).1.ne'

include small in
theorem total : (∑ x ∈ box E, weight E x) = 1 := by
  have eq : (∏ i, ∑ v ∈ allowed E i, atom E i v) = ∑ x ∈ box E, weight E x :=
    prod_univ_sum (allowed E) (atom E)
  rw [← eq]
  simp [sum_atom E small]

include small in
omit [DecidableEq D] in
theorem positive (x : D → Label) : 0 ≤ weight E x :=
  prod_nonneg (fun i _ => (limits E small i (x i)).1)

theorem transfer (x : D → Label) (i : D) (u : Label) :
    weight E x * atom E i u = weight E (Function.update x i u) * atom E i (x i) := by
  let y := Function.update x i u
  have eq : (∏ j ∈ univ.erase i, atom E j (x j)) =
      ∏ j ∈ univ.erase i, atom E j (y j) := by
    apply prod_congr rfl
    intro j hj
    rw [show y j = x j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
  unfold weight
  rw [← mul_prod_erase univ (fun j => atom E j (x j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => atom E j (y j)) (mem_univ i),eq]
  change _ = atom E i (y i) * _ * _
  rw [show y i = u from Function.update_self ..]
  ac_rfl


abbrev Query (D : Type) := (D → Label) → D × Label
variable (q : Query D)
def hit (x : D → Label) := x (q x).1 = (q x).2
def debit (x : D → Label) : ℚ := if hit q x then 1 else 0

/-- A hit is tested before the requested value is available. The choice can
depend on any other values, including earlier releases. -/
def Blind : Prop :=
  ∀ x ∈ box E, hit q x → ∀ y ∈ box E, (∀ j, j ≠ (q x).1 → x j = y j) → q y = q x

def edits := ((box E).filter (hit q)).sigma (fun x => allowed E (q x).1)
abbrev Pair (D : Type) := Σ _ : D → Label, Label
def edit (p : Pair D) := Function.update p.1 (q p.1).1 p.2

private theorem valid_update {B : Type} (a : D → Finset B) {x : D → B} {i : D} {v : B}
    (h : x ∈ piFinset a) (hv : v ∈ a i) : Function.update x i v ∈ piFinset a := by
  apply mem_piFinset.mpr
  intro j
  by_cases e : j = i
  · rw [e,Function.update_self]
    exact hv
  rw [Function.update_of_ne e]
  exact mem_piFinset.mp h j

private theorem legal_aux {B : Type} (a : D → Finset B) (s : (D → B) → Prop) [DecidablePred s]
    (k : (D → B) → D) {p : Σ _ : D → B, B}
    (hp : p ∈ ((piFinset a).filter s).sigma (fun x => a (k x))) :
    Function.update p.1 (k p.1) p.2 ∈ piFinset a := by
  rw [mem_sigma,mem_filter] at hp
  exact valid_update a hp.1.1 hp.2

theorem legal {p : Pair D} (hp : p ∈ edits E q) : edit q p ∈ box E :=
  legal_aux (allowed E) (hit q) (fun x => (q x).1) (p:=p) hp

theorem recover (blind : Blind E q) {p : Pair D} (hp : p ∈ edits E q) :
    let y := edit q p
    (⟨Function.update y (q y).1 (q y).2, y (q y).1⟩ : Pair D) = p := by
  obtain ⟨hx,h⟩ := mem_filter.mp (mem_sigma.mp hp).1
  have eq := blind _ hx h _ (legal E q hp)
    (fun j hj => (Function.update_of_ne hj _ _).symm)
  unfold hit at h
  dsimp only
  rw [eq,← h]
  simp [edit]

include small in
theorem average (blind : Blind E q) : (∑ x ∈ box E, weight E x * debit q x) ≤ ceiling := by
  have inj : Set.InjOn (edit q) ↑(edits E q) := by
    intro a ha b hb e
    have ha' := recover E q blind ha
    have hb' := recover E q blind hb
    dsimp only at ha' hb'
    rw [e] at ha'
    exact ha'.symm.trans hb'
  have sub : (edits E q).image (edit q) ⊆ box E := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact legal E q hp
  have bound : (∑ p ∈ edits E q, weight E (edit q p)) ≤ 1 := by
    rw [← sum_image inj,← total E small]
    exact sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => positive E small x)
  have hc : 0 ≤ ceiling := div_nonneg exact_limits.1 (sub_pos.mpr exact_limits.2.1).le
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right bound hc).trans (by rw [one_mul]))
  rw [sum_mul,edits,sum_sigma]
  simp only [debit,mul_ite,mul_one,mul_zero,← sum_filter]
  refine sum_le_sum ?_
  intro x _
  calc
    weight E x = ∑ u ∈ allowed E (q x).1, weight E x * atom E (q x).1 u := by
      rw [← mul_sum,sum_atom E small,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro u _
      rw [transfer]
      exact mul_le_mul_of_nonneg_left (limits E small _ _).2 (positive E small _)

#print axioms average
end
end Uniform2754.Menu.Transport.Probe
