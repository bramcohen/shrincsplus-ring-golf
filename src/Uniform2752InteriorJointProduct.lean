import Uniform2752InteriorJointDesc

/-! Assembly of the interior joint cover (InteriorJointClosure2752 section 2.3
step 2) by an injection: the choices of the first cone, the ordinary slots,
the arrival orders and the guard order embed into `Desc k q`, and the mass of
the image dominates the product of the factor masses. Each factor pays at
least one, so the total does. Only a lower bound is needed, so no bijection
is claimed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
open Finset Contacts
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {α : Type} [DecidableEq α] [Fintype α]

/-- The order mass of a tuple listing the set `E`: `1/|E|!` on each of its orders. -/
def orderMass {n : ℕ} (E : Finset α) (x : InjTuple n α) : ℚ :=
  if x.1.val = E.card ∧ ∀ i, x.2.1 i ∈ E then 1 / (E.card.factorial : ℚ) else 0

theorem orderMass_nonneg {n : ℕ} (E : Finset α) (x : InjTuple n α) : 0 ≤ orderMass E x := by
  unfold orderMass
  split_ifs
  · positivity
  · exact le_rfl

/-- The orders of a set of at most `n` elements carry total mass at least one. -/
theorem order_sum {n : ℕ} (E : Finset α) (hE : E.card ≤ n) :
    1 ≤ ∑ x : InjTuple n α, orderMass E x := by
  let m := E.card
  let emb : (Fin m ≃ E) → InjTuple n α := fun e =>
    ⟨⟨m, by omega⟩, ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩⟩
  have inj : Function.Injective emb := by
    intro e e' h
    simp only [emb, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    refine Equiv.ext fun i => Subtype.ext ?_
    simpa using congrArg (fun f => f.1 i) h
  have val (e : Fin m ≃ E) : orderMass E (emb e) = 1 / (m.factorial : ℚ) := by
    unfold orderMass
    rw [if_pos ⟨rfl, fun i => (e i).2⟩]
  have card : Fintype.card (Fin m ≃ E) = m.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [m])), Fintype.card_fin]
  have pos : (0 : ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  calc (1 : ℚ) = ∑ e : Fin m ≃ E, orderMass E (emb e) := by
        simp only [val, sum_const, card_univ, card, nsmul_eq_mul]
        field_simp
    _ = ∑ x ∈ univ.image emb, orderMass E x := (sum_image fun a _ b _ h => inj h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => orderMass_nonneg E x)

/-- Products of factor sums over a function space. -/
theorem one_le_pi_sum {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (f : ι → β → ℚ) (pos : ∀ i b, 0 ≤ f i b) (one : ∀ i, 1 ≤ ∑ b, f i b) :
    1 ≤ ∑ c : ι → β, ∏ i, f i (c i) := by
  have e := prod_univ_sum (fun _ => (univ : Finset β)) f
  rw [Fintype.piFinset_univ] at e
  rw [← e]
  calc (1 : ℚ) = ∏ _i : ι, (1 : ℚ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun i _ => one i)

theorem pi_sum_nonneg {ι β : Type} [Fintype ι] [Fintype β] (f : ι → β → ℚ)
    (pos : ∀ i b, 0 ≤ f i b) (c : ι → β) : 0 ≤ ∏ i, f i (c i) :=
  prod_nonneg fun i _ => pos i (c i)

variable {k : Fin 3} {q : ℕ}

/-- The choices recorded by a description beyond its draw-determined fields. -/
abbrev Choice (q : ℕ) :=
  InjTuple 28 Sieve.Small.Marker × (Fin 44 → OrdTerm) × (Fin 44 → InjTuple 14 (Fin q)) ×
    InjTuple 4 (Fin q)

/-- A description with the draw-determined fields of `base` and the choices `c`.
The site witnesses are a function of the choices. -/
def fill (base : Desc k q) (wit : Choice q → ReqSite → Option (Fin q)) (c : Choice q) :
    Desc k q :=
  ⟨base.date, base.triple, base.initCenters, base.blockExits, base.blockCenters, base.unresMask,
    c.2.2.1, base.compulsoryArr, base.largeArcs, c.1, base.nearCase, c.2.1, wit c, c.2.2.2⟩

theorem fill_injective (base : Desc k q) (wit : Choice q → ReqSite → Option (Fin q)) :
    Function.Injective (fill base wit) := by
  rintro ⟨s,o,e,g⟩ ⟨s',o',e',g'⟩ h
  simp only [fill, Desc.mk.injEq] at h
  obtain ⟨-,-,-,-,-,-,he,-,-,hs,-,ho,-,hg⟩ := h
  rw [hs, ho, he, hg]

/-- The cover by injection. If the mass of every filled description dominates
the product of four factor masses, each nonnegative and summing to at least one,
then the masses of all descriptions sum to at least one. -/
theorem cover_of_fill (M : Desc k q → ℚ) (M0 : ∀ x, 0 ≤ M x)
    (base : Desc k q) (wit : Choice q → ReqSite → Option (Fin q))
    (g1 : InjTuple 28 Sieve.Small.Marker → ℚ) (g2 : Fin 44 → OrdTerm → ℚ)
    (g3 : Fin 44 → InjTuple 14 (Fin q) → ℚ) (g4 : InjTuple 4 (Fin q) → ℚ)
    (p1 : ∀ x, 0 ≤ g1 x) (p2 : ∀ t x, 0 ≤ g2 t x) (p3 : ∀ s x, 0 ≤ g3 s x) (p4 : ∀ x, 0 ≤ g4 x)
    (o1 : 1 ≤ ∑ x, g1 x) (o2 : ∀ t, 1 ≤ ∑ x, g2 t x) (o3 : ∀ s, 1 ≤ ∑ x, g3 s x)
    (o4 : 1 ≤ ∑ x, g4 x)
    (dom : ∀ c : Choice q, g1 c.1 * (∏ t, g2 t (c.2.1 t)) * (∏ s, g3 s (c.2.2.1 s)) *
      g4 c.2.2.2 ≤ M (fill base wit c)) :
    1 ≤ ∑ x, M x := by
  let G : Choice q → ℚ := fun c =>
    g1 c.1 * (∏ t, g2 t (c.2.1 t)) * (∏ s, g3 s (c.2.2.1 s)) * g4 c.2.2.2
  have split : ∑ c, G c = (∑ x, g1 x) * (∑ o : Fin 44 → OrdTerm, ∏ t, g2 t (o t)) *
      (∑ e : Fin 44 → InjTuple 14 (Fin q), ∏ s, g3 s (e s)) * (∑ x, g4 x) := by
    simp only [G, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, mul_assoc]
  have a := one_le_pi_sum g2 p2 o2
  have b := one_le_pi_sum g3 p3 o3
  have one : 1 ≤ ∑ c, G c := by
    rw [split]
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le o1 a) b) o4
  calc (1 : ℚ) ≤ ∑ c, G c := one
    _ ≤ ∑ c, M (fill base wit c) := sum_le_sum fun c _ => dom c
    _ = ∑ x ∈ univ.image (fill base wit), M x :=
        (sum_image fun a _ b _ h => fill_injective base wit h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => M0 x)

#print axioms order_sum
#print axioms one_le_pi_sum
#print axioms cover_of_fill
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
