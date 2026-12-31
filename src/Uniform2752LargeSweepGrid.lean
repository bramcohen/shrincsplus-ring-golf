import Uniform2752LargeSweepWindow
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

/-- The interval of successors for a short marker after undoing
the outer-child displacement. -/
def onStrip (z l x : ℕ) : Prop :=
  ∃ j < 2^l, (z + 2^(l-1)) % 2049 = (x * 2^l + j) % 2049

theorem strip_hit {base common src dst x z shift m : ℕ}
    (hs : src % 2049 = (base + 1024 + x) % 2049)
    (hb : (base * 2^(m+1)) % 2049 = (common + shift) % 2049)
    (hd : dst % 2049 = (common + z) % 2049)
    (hit : (fiber src (m+1) dst).Nonempty) :
    onStrip (rewind z shift) (m+1) x := by
  obtain ⟨b,h⟩ := hit
  have edge := (mem_filter.mp h).2
  unfold endpoint at edge
  have eq : (src * 2^(m+1) + encode (m+1) b) % 2049 =
      ((base+1024+x) * 2^(m+1) + encode (m+1) b) % 2049 := by
    rw [Nat.add_mod,Nat.mul_mod,hs,← Nat.mul_mod,← Nat.add_mod]
  rw [eq] at edge
  have step : ((base+1024+x) * 2^(m+1) + encode (m+1) b + 2^m) =
      base * 2^(m+1) + (x * 2^(m+1) + encode (m+1) b) + 2049 * 2^m := by
    rw [pow_succ]
    ring
  let a := x * 2^(m+1) + encode (m+1) b
  have same : (common + (a+shift)) % 2049 = (common + (z+2^m)) % 2049 := by
    rw [← add_assoc,add_right_comm common a,← add_assoc common z,Nat.add_mod,← hb,← Nat.add_mod]
    unfold a
    rw [← Nat.add_mul_mod_self_left _ 2049 (2^m),← step]
    have alt := congrArg (fun v => v % 2049) edge
    simp only [Nat.mod_mod,hd] at alt
    rw [Nat.add_mod,alt,← Nat.add_mod]
  have cut : a+shift ≡ z+2^m [MOD 2049] := Nat.ModEq.add_left_cancel' common same
  refine ⟨encode (m+1) b,small _ _,?_⟩
  rw [Nat.succ_sub_one]
  change (rewind z shift + 2^m) % 2049 = a % 2049
  rw [← rewind_eq cut.symm]
  unfold rewind
  rw [Nat.mod_add_mod,add_right_comm]

theorem Leg.strip {d : Leg} {base common x z shift : ℕ}
    (hs : d.src % 2049 = (base+1024+x) % 2049)
    (hb : (base * 2^d.lag) % 2049 = (common + shift) % 2049)
    (hd : d.dst % 2049 = (common + z) % 2049)
    (h : d.delta ≠ 0) : onStrip (rewind z shift) d.lag x := by
  have live := (d.support h).1
  have hit : (fiber d.src d.lag d.dst).Nonempty := (d.support h).2.2
  obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show d.lag ≠ 0 by unfold lag; omega)
  rw [eq] at hb hit ⊢
  exact strip_hit hs hb hd hit
variable {X : Type}
open scoped Classical

/-- Each cell indexes a contact lag and a horizontal marker coordinate.
The age is the root lag n minus the contact lag and two initial turns. -/
def markerGrid (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 10 ×ˢ Icc 0 128).filter (fun p =>
    p.1+2 ≤ n ∧ n ≤ p.1+9 ∧ p.2 ≤ 2^(n-p.1-2))

def markerJ (A : ℕ → ℕ → ℚ) (n z : ℕ) :=
  ∑ p ∈ markerGrid n, if onStrip z p.1 p.2 then
    A (n-p.1-2) p.2 * lagCharge p.1 else 0

theorem marker_sum (S : Finset X) (d : X → Leg) (x : X → ℕ)
    (n z : ℕ) (A : ℕ → ℕ → ℚ) (pos : ∀ i j, 0 ≤ A i j)
    (age : ∀ y ∈ S, (d y).delta ≠ 0 →
      (d y).lag+2 ≤ n ∧ n ≤ (d y).lag+9 ∧ x y ≤ 2^(n-(d y).lag-2))
    (inside : ∀ y ∈ S, (d y).delta ≠ 0 → onStrip z (d y).lag (x y))
    (one : ∀ y ∈ S, ∀ w ∈ S, (d y).delta ≠ 0 → (d w).delta ≠ 0 →
      (d y).lag = (d w).lag → x y = x w → y = w) :
    ∑ y ∈ S, A (n-(d y).lag-2) (x y) * (d y).delta ≤ markerJ A n z := by
  let F := S.filter (fun y => (d y).delta ≠ 0)
  let f := fun y => ((d y).lag,x y)
  let g := fun p : ℕ × ℕ =>
    if onStrip z p.1 p.2 then A (n-p.1-2) p.2 * lagCharge p.1 else 0
  have inj : Set.InjOn f (↑F) := by
    intro y hy w hw eq
    obtain ⟨a,b⟩ := mem_filter.mp hy
    obtain ⟨c,e⟩ := mem_filter.mp hw
    exact one y a w c b e (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  have sub : F.image f ⊆ markerGrid n := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    obtain ⟨a,b⟩ := mem_filter.mp hy
    have h := age y a b
    have lo := ((d y).support b).1
    have hi := ((d y).support b).2.1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ⟨Nat.zero_le _,?_⟩⟩,h⟩
    · simp only [f,Leg.lag]; omega
    · exact h.2.2.trans (Nat.pow_le_pow_right (by decide) (show n-(d y).lag-2 ≤ 7 by omega))
  calc
    _ = ∑ y ∈ F, A (n-(d y).lag-2) (x y) * (d y).delta := by
      symm
      refine sum_subset (filter_subset _ _) fun y hy hn => ?_
      have hz : (d y).delta = 0 := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hy,h⟩)
      rw [hz,mul_zero]
    _ = ∑ p ∈ F.image f, g p := by
      rw [sum_image inj]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨a,b⟩ := mem_filter.mp hy
      simp only [g,f,if_pos (inside y a b),(d y).exact_charge b]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg sub fun p _ _ => ?_
      unfold g
      split
      · exact mul_nonneg (pos _ _) (by unfold lagCharge; positivity)
      · exact le_rfl

#print axioms marker_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
