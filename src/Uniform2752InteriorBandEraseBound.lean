import Uniform2752InteriorBandAgeSum

/-! For a fixed remnant, the original set and the ordered deletion
are encoded without multiplicity by ages and positions. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
open scoped Classical
set_option autoImplicit false

noncomputable section

variable {n : ℕ}

abbrev Pick (n : ℕ) := Finset Arc × (Fin n → Arc)

def code (p : Pick n) := (fun i => age (p.2 i),fun i => (p.2 i).2)

structure Deletes (R : Finset Arc) (p : Pick n) : Prop where
  sub : ∀ i, p.2 i ∈ p.1
  inj : Function.Injective p.2
  inside : ∀ i, interior (p.2 i)
  rest : p.1 \ univ.image p.2 = R

variable {R : Finset Arc} {p q : Pick n}

theorem Deletes.unique (h : Deletes R p) (k : Deletes R q) (eq : code p = code q) : p = q := by
  have e : p.2 = q.2 := by
    funext i
    exact age_inj (h.inside i) (k.inside i)
      (congrFun (Prod.mk.inj eq).1 i) (congrFun (Prod.mk.inj eq).2 i)
  have a := recover h.sub
  have b := recover k.sub
  rw [h.rest,e] at a
  rw [k.rest] at b
  exact Prod.ext (a.symm.trans b) e

theorem Deletes.gap (h : Deletes R p) :
    (missing R).card - min 128 (∑ i, span (age (p.2 i))) ≤ (missing p.1).card := by
  have le : (missing R).card ≤ 128 := by
    simpa using card_le_card (show missing R ⊆ range 128 from sdiff_subset)
  have bound := lost p.1 (univ.image p.2)
  rw [h.rest,erased_width p.2 h.inj h.inside] at bound
  omega

theorem completion_bound (F : Finset (Pick n)) (ok : ∀ p ∈ F, Deletes R p)
    (f : (Fin n → Fin 3) → ℚ) (f0 : ∀ s, 0 ≤ f s) (price : Pick n → ℚ)
    (pay : ∀ p ∈ F, price p ≤ f (code p).1)
    (w : Fin n → Fin 3 → Fin 33 → ℚ) (u : Fin n → ℚ)
    (w0 : ∀ i j x, 0 ≤ w i j x) (cap : ∀ i j, ∑ x, w i j x ≤ units j * u i) :
    ∑ p ∈ F, (∏ i, w i (age (p.2 i)) (p.2 i).2) * price p ≤ (∑ g : Fin n → Fin 3, (∏ i, units (g i)) * f g) * ∏ i, u i := by
  let val := fun c : (Fin n → Fin 3) × (Fin n → Fin 33) =>
    (∏ i, w i (c.1 i) (c.2 i)) * f c.1
  have inj : Set.InjOn code (↑F : Set (Pick n)) :=
    fun _ hp _ hq e => (ok _ hp).unique (ok _ hq) e
  have top : ∑ c, val c ≤ (∑ g : Fin n → Fin 3, (∏ i, units (g i)) * f g) * ∏ i, u i := by
    rw [Fintype.sum_prod_type]
    unfold val
    simp_rw [← sum_mul]
    rw [sum_mul]
    refine sum_le_sum fun g _ => ?_
    have e : (∑ p : Fin n → Fin 33, ∏ i, w i (g i) (p i)) = ∏ i, ∑ x, w i (g i) x := by
      rw [Fintype.prod_sum]
    rw [e,mul_right_comm _ (f _),← prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod (fun i _ => sum_nonneg fun x _ => w0 i _ x) (fun i _ => cap i _)) (f0 _)
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ (F.image code))
    (fun c _ _ => show 0 ≤ val c from mul_nonneg
      (prod_nonneg fun i _ => w0 i _ _) (f0 _))).trans top)
  rw [sum_image inj]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (pay p hp) (prod_nonneg fun i _ => w0 i _ _)

theorem erase_bound (F : Finset (Pick n)) (ok : ∀ p ∈ F, Deletes R p)
    (f : ℕ → ℚ) (f0 : ∀ s, 0 ≤ f s) (price : Pick n → ℚ)
    (pay : ∀ p ∈ F, ∀ s ≤ 128, (n = 0 → s = 0) →
      (missing R).card - s ≤ (missing p.1).card → price p ≤ f s)
    (w : Fin n → Fin 3 → Fin 33 → ℚ) (u : Fin n → ℚ)
    (w0 : ∀ i j x, 0 ≤ w i j x) (cap : ∀ i j, ∑ x, w i j x ≤ units j * u i) :
    ∑ p ∈ F, (∏ i, w i (age (p.2 i)) (p.2 i).2) * price p ≤ bins f n 0 * ∏ i, u i := by
  rw [bins_eq]
  simp only [zero_add]
  refine completion_bound F ok (fun g => f (min 128 (∑ i, span (g i))))
    (fun _ => f0 _) price ?_ w u w0 cap
  intro p hp
  apply pay p hp _ (min_le_left _ _) _ (ok p hp).gap
  intro eq
  subst n
  simp

#print axioms completion_bound
#print axioms erase_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
