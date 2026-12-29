import Uniform2752InteriorBandAntichain

/-! One price term for every multiplicity vector of an ordinary
marker monomial, retaining any prescribed set of its outgoing sites. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset Columns.Fanout
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {X : Type} {k : X → Key} {S J : Finset X}
  {F : Finset (Finset X)} {K : Counts}

def shape (k : X → Key) := counts (kind ∘ k)

def ways (r : Kind) (K j : Counts) := ∏ i, choices (capacity r) K j i

def units (p : Kind → ℚ) (K : Counts) := ∏ i, (p i)^(K i)

theorem factors (m : Finset X) (p : Kind → ℚ) :
    ∏ x ∈ m, p (kind (k x)) = units p (shape k m) := by
  rw [← prod_fiberwise_of_maps_to (fun x _ => mem_univ (kind (k x)))]
  refine prod_congr rfl fun i _ => ?_
  change (∏ x ∈ part (kind ∘ k) m i, p (kind (k x))) = p i ^ (part (kind ∘ k) m i).card
  rw [← prod_const]
  exact prod_congr rfl fun x hx => congrArg p (mem_filter.mp hx).2

def top (r : Kind) (K : Counts) := (0 < K r ∧ ∀ i, r < i → K i = 0) ∨ (∀ i, K i = 0)

theorem ways_bound (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (legal : ∀ m ∈ F, J ⊆ m ∧ shape k m = K)
    (pool : ∀ m ∈ F, m ⊆ S) (anti : ∀ m ∈ F, antichain k m)
    (r : Kind) (high : top r K) : F.card ≤ ways r K (shape k J) := by
  rcases high with ⟨pos,peak⟩ | zero
  · exact antichain_bound validAt inj legal pool anti r pos peak
  have ss : F ⊆ {∅} := by
    intro m hm
    apply mem_singleton.mpr
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have mem : x ∈ part (kind ∘ k) m (kind (k x)) := mem_filter.mpr ⟨hx,rfl⟩
    have pos : 0 < shape k m (kind (k x)) := card_pos.mpr ⟨x,mem⟩
    rw [(legal m hm).2,zero] at pos
    exact lt_irrefl _ pos
  simpa [ways,choices,zero] using card_le_card ss

theorem group_bound (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (legal : ∀ m ∈ F, J ⊆ m ∧ shape k m = K)
    (pool : ∀ m ∈ F, m ⊆ S) (anti : ∀ m ∈ F, antichain k m)
    (r : Kind) (high : top r K) (P : X → ℚ) (p : Kind → ℚ)
    (p0 : ∀ i, 0 ≤ p i) (pay : ∀ x ∈ S, 0 ≤ P x ∧ P x ≤ p (kind (k x)))
    (coeff : Finset X → ℚ) (c : ℚ) (c0 : 0 ≤ c) (cap : ∀ m ∈ F, coeff m ≤ c) :
    ∑ m ∈ F, coeff m * (∏ x ∈ m, P x) ≤
      (ways r K (shape k J) : ℚ) * (c * units p K) := by
  calc
    _ ≤ ∑ _ ∈ F, c * units p K := by
      refine sum_le_sum fun m hm => ?_
      have bound (x : X) (hx : x ∈ m) := pay x (pool m hm hx)
      rw [← (legal m hm).2,← factors]
      exact mul_le_mul (cap m hm)
        (prod_le_prod (fun x hx => (bound x hx).1) (fun x hx => (bound x hx).2))
        (prod_nonneg fun x hx => (bound x hx).1) c0
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (ways_bound validAt inj legal pool anti r high))
        (mul_nonneg c0 (prod_nonneg fun i _ => pow_nonneg (p0 i) _))

#print axioms group_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
