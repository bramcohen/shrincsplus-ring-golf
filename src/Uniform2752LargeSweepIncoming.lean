import Uniform2752LargeSweepGuard
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type}

def lagCharge (n : ℕ) := ((2^(11-n)-1 : ℕ) : ℚ) / 2048

def Leg.lag (d : Leg) := d.start-d.finish

theorem Leg.exact_charge (d : Leg) (h : d.delta ≠ 0) : d.delta = lagCharge d.lag := by
  obtain ⟨live,hi,hit⟩ := d.support h
  rw [delta,if_pos (show d.live from live),lagExtra,if_pos ⟨by omega,hit⟩]
  rfl

/-- A D or O contribution has at most one contributing site per lag.
Only nonzero edges require this uniqueness. -/
def uniqueLag (S : Finset X) (d : X → Leg) :=
  ∀ x ∈ S, ∀ y ∈ S, (d x).delta ≠ 0 → (d y).delta ≠ 0 →
    (d x).lag = (d y).lag → x = y


theorem weighted_lag_sum (S : Finset X) (d : X → Leg) (lags : Finset ℕ)
    (A : ℕ → ℚ) (ha : ∀ n, 0 ≤ A n)
    (inj : uniqueLag S d) (mem : ∀ x ∈ S, (d x).delta ≠ 0 → (d x).lag ∈ lags) :
    ∑ x ∈ S, A (d x).lag * (d x).delta ≤ ∑ n ∈ lags, A n * lagCharge n := by
  let F := S.filter fun x => (d x).delta ≠ 0
  let f := fun x => (d x).lag
  have one : Set.InjOn f (↑F) := by
    intro x hx y hy h
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨c,e⟩ := mem_filter.mp hy
    exact inj x a y c b e h
  have sub : F.image f ⊆ lags := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact mem x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  calc
    _ = ∑ x ∈ F, A (d x).lag * (d x).delta := by
      symm
      refine sum_subset (filter_subset _ _) fun x hx hn => ?_
      have hz : (d x).delta = 0 := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hx,h⟩)
      rw [hz,mul_zero]
    _ = ∑ n ∈ F.image f, A n * lagCharge n := by
      rw [sum_image one]
      exact sum_congr rfl fun x hx => congrArg (A (d x).lag * ·) ((d x).exact_charge (mem_filter.mp hx).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => mul_nonneg (ha n) (by unfold lagCharge; positivity))

theorem weighted_pair (S T : Finset X) (a b : X → Leg) (guard : Bool)
    (A : ℕ → ℚ) (pos : ∀ n, 0 ≤ A n)
    (ha : uniqueLag S a) (hb : uniqueLag T b)
    (lowD : ∀ x ∈ S, (a x).delta ≠ 0 → (if guard then 9 else 10) ≤ (a x).lag)
    (lowO : ∀ x ∈ T, (b x).delta ≠ 0 → (if guard then 8 else 9) ≤ (b x).lag) :
    (∑ x ∈ S, A (a x).lag * (a x).delta) + (∑ x ∈ T, A ((b x).lag+1) * (b x).delta) ≤
      (if guard then 10*A 9 + 4*A 10 + A 11 else 4*A 10 + A 11) / 2048 := by
  let D : Finset ℕ := if guard then {9,10} else {10}
  let O : Finset ℕ := if guard then {8,9,10} else {9,10}
  have hi (d : Leg) (h : d.delta ≠ 0) : d.lag ≤ 10 := by
    have := (d.support h).2.1
    unfold Leg.lag
    omega
  refine (add_le_add (weighted_lag_sum S a D A pos ha ?_) (weighted_lag_sum T b O (fun n => A (n+1)) (fun n => pos _) hb ?_)).trans ?_
  · intro x hx h
    have lo := lowD x hx h
    have up := hi _ h
    cases guard <;> simp [D] at lo ⊢ <;> omega
  · intro x hx h
    have lo := lowO x hx h
    have up := hi _ h
    cases guard <;> simp [O] at lo ⊢ <;> omega
  · cases guard <;> norm_num [D,O,lagCharge] <;> exact le_of_eq (by ring)

theorem pair_charge (S T : Finset X) (a b : X → Leg) (guard : Bool)
    (ha : uniqueLag S a) (hb : uniqueLag T b)
    (lowD : ∀ x ∈ S, (a x).delta ≠ 0 → (if guard then 9 else 10) ≤ (a x).lag)
    (lowO : ∀ x ∈ T, (b x).delta ≠ 0 → (if guard then 8 else 9) ≤ (b x).lag) :
    (∑ x ∈ S, (a x).delta) + (∑ x ∈ T, (b x).delta) ≤
      (if guard then 15 else 5) / 2048 := by
  have h := weighted_pair S T a b guard (fun _ => 1) (fun _ => zero_le_one) ha hb lowD lowO
  norm_num at h
  exact h

/-- Exit labels can share a lag. Their total count is bounded by
the corresponding block limit. -/
theorem exit_sum (S : Finset X) (d : X → Leg) (guard : Bool) (e : ℕ)
    (low : ∀ x ∈ S, (d x).delta ≠ 0 → (if guard then 9 else 10) ≤ (d x).lag)
    (limit : (S.filter fun x => (d x).delta ≠ 0).card ≤ e) :
    (∑ x ∈ S, (d x).delta) ≤ (e : ℚ) * ((if guard then 3 else 1) / 2048) := by
  let F := S.filter fun x => (d x).delta ≠ 0
  let p : ℚ := (if guard then 3 else 1) / 2048
  have bound (x) (hx : x ∈ F) : (d x).delta ≤ p := by
    obtain ⟨a,h⟩ := mem_filter.mp hx
    have lo := low x a h
    have hi : (d x).lag ≤ 10 := by
      have := ((d x).support h).2.1
      unfold Leg.lag
      omega
    rw [(d x).exact_charge h]
    cases guard
    · have eq : (d x).lag = 10 := by simp at lo; omega
      norm_num [p,lagCharge,eq]
    · have eq : (d x).lag = 9 ∨ (d x).lag = 10 := by simp at lo; omega
      rcases eq with eq | eq <;> norm_num [p,lagCharge,eq]
  calc
    _ = ∑ x ∈ F, (d x).delta := by
      symm
      refine sum_subset (filter_subset _ _) fun x hx hn => ?_
      exact Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hx,h⟩)
    _ ≤ ∑ _x ∈ F, p := sum_le_sum bound
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr limit) (by cases guard <;> norm_num [p])

#print axioms weighted_pair
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
