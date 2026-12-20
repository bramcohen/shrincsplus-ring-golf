import Uniform2754HighSourceOrderedEventOrdTransferMask

/-! An empty site cannot send a request. A root or marked parent may
serve either child once. At a hidden site every copy must send. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest

inductive Supply
  | vacant
  | single
  | hidden

def supplyCost (s : Supply) (q : ℝ) (M a b : ℕ) : ℝ :=
  match s with
  | .vacant => if a = 0 ∧ b = 0 then 1 else 0
  | .single => if a ≤ 1 ∧ b ≤ 1 then 1 else 0
  | .hidden => parentCost q M a b

def baseCost (s : Supply) (q : ℝ) (u v : Bool) : ℝ :=
  match s with
  | .vacant => if u || v then 0 else 1
  | .single => 1
  | .hidden => maskWeight q u v

theorem supply_nn (s : Supply) {q : ℝ} (hq : 0 ≤ q) (M a b : ℕ) :
    0 ≤ supplyCost s q M a b := by
  cases s <;> simp only [supplyCost]
  · split <;> norm_num
  · split <;> norm_num
  · exact parentCost_nn hq _ _ _

theorem base_nn (s : Supply) {q : ℝ} (hq : 0 ≤ q) (u v : Bool) :
    0 ≤ baseCost s q u v := by
  cases s <;> cases u <;> cases v <;> simp [baseCost,maskWeight]
  positivity

structure Radii (s : Supply) (q l r : ℝ) (u v : Bool) : Prop where
  left : 0 ≤ l
  right : 0 ≤ r
  hidden : s = .hidden → q ≤ l ∧ q ≤ r
  both : s = .hidden → u = true → v = true → radius q ≤ l ∧ radius q ≤ r

theorem supply_mask {s : Supply} {q l r : ℝ} {u v : Bool} (hq : 0 ≤ q)
    (h : Radii s q l r u v) (M a b : ℕ)
    (ha : decide (0 < a) = u) (hb : decide (0 < b) = v) :
    supplyCost s q M a b ≤ baseCost s q u v * l^(a-1) * r^(b-1) := by
  have hn := mul_nonneg (mul_nonneg (base_nn s hq u v) (pow_nonneg h.left (a-1)))
    (pow_nonneg h.right (b-1))
  cases s with
  | vacant =>
    rw [supplyCost]
    split
    next he =>
      obtain ⟨rfl,rfl⟩ := he
      subst u v
      simp [baseCost]
    · exact hn
  | single =>
    rw [supplyCost]
    split
    next he => simp [baseCost,Nat.sub_eq_zero_of_le he.1,Nat.sub_eq_zero_of_le he.2]
    · exact hn
  | hidden =>
    exact parent_mask hq (h.hidden rfl).1 (h.hidden rfl).2 (h.both rfl) M a b ha hb

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem supply_ring (σ : Equiv.Perm ι) (s : ι → Supply) (M n : ι → ℕ)
    (p e q l r : ι → ℝ) (u v : ι → Bool)
    (hp : ∀ i, 0 ≤ p i) (he : ∀ i, 0 ≤ e i)
    (h : ∀ i, Radii (s i) (p i) (l i) (r (σ i)) (u i) (v (σ i)))
    (hq : ∀ i, 2 ≤ n i → 0 < q i ∧ e i*(l i+r i) ≤ q i) :
    (∏ i, e i ^ (n i-1)) *
      (∑ x ∈ Fintype.piFinset (fun i => splits (u i) (v i) (n i)),
        ∏ i, supplyCost (s i) (p i) (M i) (x i).1 (x (σ i)).2) ≤
    (∏ i, q i ^ (n i-1)) *
      ∏ i, baseCost (s i) (p i) (u i) (v (σ i)) *
        letterCost (e i) (q i) (l i) (r i) (u i) (v i) (n i) := by
  have hr (j : ι) : 0 ≤ r j := by
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact (h i).right
  exact ring_compressed σ e q l r (fun i => baseCost (s i) (p i) (u i) (v (σ i))) u v n
    (fun i => supplyCost (s i) (p i) (M i)) he (fun i => (h i).left) hr
    (fun i => base_nn _ (hp i) _ _) hq (fun i => supply_nn _ (hp i) _)
    (fun i => supply_mask (hp i) (h i) (M i))

#print axioms supply_ring
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
/-! Separate the hidden multiplicities from the choices of which
parents supply a child. The admissible edge patterns may enforce the
canonical leg independently of the multiplicities. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest

def indices (s : Supply) (M : ℕ) : Finset ℕ :=
  match s with
  | .hidden => range M
  | _ => {0}

def ways (s : Supply) (m a b : ℕ) : ℕ :=
  match s with
  | .vacant => if a = 0 ∧ b = 0 then 1 else 0
  | .single => if a ≤ 1 ∧ b ≤ 1 then 1 else 0
  | .hidden => tally (allocations (m+1)) a b

theorem cost_eq (s : Supply) (p : ℝ) (M a b : ℕ) :
    supplyCost s p M a b = ∑ m ∈ indices s M, p^m * (ways s m a b : ℝ) := by
  cases s <;> simp [supplyCost,parentCost,indices,ways,apply_ite Nat.cast]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Pattern (ι : Type) := (ι → Bool) × (ι → Bool)

def distribution (n : ι → ℕ) (z : Pattern ι) :=
  Fintype.piFinset fun i => splits (z.1 i) (z.2 i) (n i)

def countAt (σ : Equiv.Perm ι) (s : ι → Supply) (n m : ι → ℕ) (z : Pattern ι) : ℕ :=
  ∑ x ∈ distribution n z, ∏ i, ways (s i) (m i) (x i).1 (x (σ i)).2

theorem sum_counts (σ : Equiv.Perm ι) (s : ι → Supply) (n M : ι → ℕ)
    (p : ι → ℝ) (z : Pattern ι) :
    (∑ m ∈ Fintype.piFinset (fun i => indices (s i) (M i)),
      (∏ i, p i ^ m i) * (countAt σ s n m z : ℝ)) =
    ∑ x ∈ distribution n z,
      ∏ i, supplyCost (s i) (p i) (M i) (x i).1 (x (σ i)).2 := by
  simp only [countAt,Nat.cast_sum,Nat.cast_prod,mul_sum,← prod_mul_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [cost_eq,prod_univ_sum]

theorem compress_patterns (σ : Equiv.Perm ι) (s : ι → Supply) (M n : ι → ℕ)
    (p e q l r : ι → ℝ) (Z : Finset (Pattern ι))
    (hp : ∀ i, 0 ≤ p i) (he : ∀ i, 0 ≤ e i)
    (h : ∀ z ∈ Z, ∀ i, Radii (s i) (p i) (l i) (r (σ i)) (z.1 i) (z.2 (σ i)))
    (hq : ∀ i, 2 ≤ n i → 0 < q i ∧ e i*(l i+r i) ≤ q i) :
    (∏ i, e i ^ (n i-1)) *
      (∑ m ∈ Fintype.piFinset (fun i => indices (s i) (M i)),
        (∏ i, p i ^ m i) * (∑ z ∈ Z, (countAt σ s n m z : ℝ))) ≤
    (∏ i, q i ^ (n i-1)) *
      ∑ z ∈ Z, ∏ i, baseCost (s i) (p i) (z.1 i) (z.2 (σ i)) *
        letterCost (e i) (q i) (l i) (r i) (z.1 i) (z.2 i) (n i) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro z hz
  rw [← mul_sum,sum_counts]
  exact supply_ring σ s M n p e q l r z.1 z.2 hp he (h z hz) hq

#print axioms compress_patterns
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
