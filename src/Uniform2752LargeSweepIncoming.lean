import Uniform2752LargeSweepExit
import Mathlib.Tactic.NormNum
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
set_option autoImplicit false
open Finset
theorem guard_apart {a b z : ℕ} (low : 512 ≤ z) (high : z ≤ 1537)
    (lo : b < a+512) (hi : a < b+512) :
    ¬ a ≡ b+z [MOD 2049] := by
  intro e
  have lower : a < b+z := by omega
  have upper : b+z-a < 2049 := by omega
  have h : 0 ≡ b+z-a [MOD 2049] := by
    apply Nat.ModEq.add_left_cancel' a
    rw [Nat.add_zero,Nat.add_sub_of_le lower.le]
    exact e
  change 0%2049 = (b+z-a)%2049 at h
  rw [Nat.mod_eq_of_lt upper] at h
  omega

/-- Adding k to the source handles both ordinary and shifted markers.
The target suffix t need not use the same bits as the contact. -/
theorem guard_miss {base src dst k x t z m : ℕ}
    (hs : (src+k) % 2049 = (base + 1024 + x) % 2049)
    (hd : dst % 2049 = (base * 2^(m+1) + t + z) % 2049)
    (low : 512 ≤ z) (high : z ≤ 1537)
    (lo : k * 2^(m+1) + 2^m + t < 512)
    (hi : x * 2^(m+1) + 2^(m+1) ≤ k * 2^(m+1) + 2^m + 512) :
    ¬ (fiber src (m+1) dst).Nonempty := by
  rintro ⟨b,hb⟩
  have bsmall := small (m+1) b
  have edge := (mem_filter.mp hb).2
  unfold endpoint at edge
  have shift : ((base+1024+x)*2^(m+1) + encode (m+1) b + 2^m) =
      base * 2^(m+1) + (x * 2^(m+1) + encode (m+1) b) + 2049 * 2^m := by
    rw [pow_succ]
    ring
  have same : (base * 2^(m+1) + (x * 2^(m+1) + encode (m+1) b)) % 2049 =
      (base * 2^(m+1) + (k*2^(m+1)+2^m+t+z)) % 2049 := by
    have eq : ((base+1024+x)*2^(m+1) + encode (m+1) b) % 2049 =
        ((src+k)*2^(m+1) + encode (m+1) b) % 2049 := by
      rw [Nat.add_mod,Nat.mul_mod,← hs,← Nat.mul_mod,← Nat.add_mod]
    rw [← Nat.add_mul_mod_self_left _ 2049 (2^m),← shift,
      Nat.add_mod,eq,← Nat.add_mod,add_mul,add_right_comm (src*_)]
    have alt := congrArg (fun v => v % 2049) edge
    simp only [Nat.mod_mod,hd] at alt
    rw [add_assoc (src*_+_),Nat.add_mod,alt,← Nat.add_mod]
    congr 1
    ring
  exact guard_apart low high (by omega : k*2^(m+1)+2^m+t < x*2^(m+1)+encode (m+1) b+512)
    (by omega) (Nat.ModEq.add_left_cancel' (base * 2^(m+1)) same)
theorem guard_D {base src dst x t z m : ℕ}
    (hs : src % 2049 = (base + 1024 + x) % 2049) (hx : x ≤ 1)
    (hd : dst % 2049 = (base * 2^(m+1) + t + z) % 2049)
    (low : 512 ≤ z) (high : z ≤ 1537) (ht : t < 2^(m+1)) (short : m+1 ≤ 8) :
    ¬ (fiber src (m+1) dst).Nonempty := by
  have power : 2^m ≤ 128 := Nat.pow_le_pow_right (by decide) (show m ≤ 7 by omega)
  have span := Nat.mul_le_mul_right (2^(m+1)) hx
  apply guard_miss (k := 0) hs hd low high <;>
    simp only [zero_mul,one_mul,pow_succ] at ht span ⊢ <;> omega

theorem guard_O {base src dst x t z m : ℕ}
    (hs : (src+1) % 2049 = (base + 1024 + x) % 2049) (hx : x ≤ 3)
    (hd : dst % 2049 = (base * 2^(m+1) + t + z) % 2049)
    (low : 512 ≤ z) (high : z ≤ 1537) (ht : t < 2^(m+1)) (short : m+1 ≤ 7) :
    ¬ (fiber src (m+1) dst).Nonempty := by
  have power : 2^m ≤ 64 := Nat.pow_le_pow_right (by decide) (show m ≤ 6 by omega)
  have span := Nat.mul_le_mul_right (2^(m+1)) hx
  apply guard_miss hs hd low high <;>
    simp only [one_mul,pow_succ] at ht span ⊢ <;> omega

theorem guard_X {base src dst x t z m n : ℕ}
    (hs : src % 2049 = (base + 1024 + x) % 2049) (hx : x ≤ 2^(n-(m+1)))
    (hd : dst % 2049 = (base * 2^(m+1) + t + z) % 2049)
    (low : 512 ≤ z) (high : z ≤ 1537) (ht : t < 2^n) (lag : m+1 ≤ n) (short : n ≤ 8) :
    ¬ (fiber src (m+1) dst).Nonempty := by
  have power : 2^m ≤ 128 := Nat.pow_le_pow_right (by decide) (show m ≤ 7 by omega)
  have total : 2^n ≤ 256 := Nat.pow_le_pow_right (by decide) short
  have span := Nat.mul_le_mul_right (2^(m+1)) hx
  rw [← pow_add,Nat.sub_add_cancel lag] at span
  apply guard_miss (k := 0) hs hd low high <;>
    simp only [zero_mul,pow_succ] at span ⊢ <;> omega
theorem guard_exit {base src dst x t z n : ℕ}
    (hs : (src+1) % 2049 = (base + x) % 2049) (hx : x ≤ 2)
    (hd : dst % 2049 = (base * 2^n + t + z) % 2049)
    (low : 512 ≤ z) (high : z ≤ 1537) (ht : t < 2^n) (short : n ≤ 8) :
    ¬ (fiber src n dst).Nonempty := by
  rintro ⟨b,hb⟩
  have bsmall := small n b
  have span := Nat.mul_le_mul_right (2^n) hx
  have power : 2^n ≤ 256 := Nat.pow_le_pow_right (by decide) short
  have edge := (mem_filter.mp hb).2
  unfold endpoint at edge
  have same : (base * 2^n + (x * 2^n + encode n b)) % 2049 =
      (base * 2^n + (2^n+t+z)) % 2049 := by
    rw [← add_assoc,← add_mul,Nat.add_mod,Nat.mul_mod,← hs,
      ← Nat.mul_mod,← Nat.add_mod,add_mul,one_mul,add_right_comm (src*_)]
    have alt := congrArg (fun v => v % 2049) edge
    simp only [Nat.mod_mod,hd] at alt
    rw [Nat.add_mod,alt,← Nat.add_mod]
    congr 1
    ring
  exact guard_apart low high (by omega : 2^n+t < x*2^n+encode n b+512)
    (by omega) (Nat.ModEq.add_left_cancel' (base * 2^n) same)
end
noncomputable section
set_option autoImplicit false
open Finset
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
