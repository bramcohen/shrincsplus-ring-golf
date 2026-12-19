import Uniform2754HighSourceOrderedEventBoundaryLink
/-!
Domination over per-helper states (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

The replacement of the false `monotone_dom`.  A helper has a STATE `s : S` (for the tail: the set of Guard atoms it supplies), `n0 : S` the empty state.  The true law of a slot is at most the model law on every state other than `n0` (the mass that is not in the model goes to `n0`), and the event is monotone in the sense that replacing a slot's state by `n0` never helps.  Then the true probability is at most the model value, which is an independent product.  No order on `S` is needed.

* `stSum` : `sum_f (prod_i mu_i (f i)) * F f`, the product-law expectation.
* `dom_none` : induction on the number of slots; the one-slot step is `sum_s (nu s - mu s) (g s - g n0) >= 0`.
* `box_states` : `avg (ind (history H) * F (sigma o b)) = sum_f F f * prod_i P(H i and sigma = f i)` (fibres of `sigma o b`, `avg_fiber`, `historyProb` for the box `H_i and sigma = f_i`).
* `states_dom` : `avg (ind (history H) * F (sigma o b)) <= (prod_i P(H i)) * stSum nu F`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

section Pure
variable {S : Type} [Fintype S] [DecidableEq S]

/-- The product-law expectation of `F` over state vectors. -/
def stSum {q : ℕ} (μ : Fin q → S → ℚ) (F : (Fin q → S) → ℚ) : ℚ :=
  ∑ f : Fin q → S, (∏ i, μ i (f i)) * F f

theorem stSum_succ {q : ℕ} (μ : Fin (q + 1) → S → ℚ) (F : (Fin (q + 1) → S) → ℚ) :
    stSum μ F = ∑ a, μ 0 a * stSum (fun i => μ i.succ) (fun f => F (Fin.cons a f)) := by
  unfold stSum
  rw [← (Fin.consEquiv (fun _ : Fin (q + 1) => S)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

theorem stSum_nonneg_of {q : ℕ} (μ : Fin q → S → ℚ) (F : (Fin q → S) → ℚ) (hμ : ∀ i s, 0 ≤ μ i s)
    (hF : ∀ f, 0 ≤ F f) : 0 ≤ stSum μ F :=
  Finset.sum_nonneg fun f _ => mul_nonneg (Finset.prod_nonneg fun i _ => hμ i _) (hF f)

theorem dom_none (n0 : S) : ∀ (q : ℕ) (μ ν : Fin q → S → ℚ) (F : (Fin q → S) → ℚ),
    (∀ i s, 0 ≤ μ i s) → (∀ i s, 0 ≤ ν i s) → (∀ i, ∑ s, μ i s = 1) → (∀ i, ∑ s, ν i s = 1) →
    (∀ i s, s ≠ n0 → μ i s ≤ ν i s) → (∀ f i, F (Function.update f i n0) ≤ F f) →
    stSum μ F ≤ stSum ν F := by
  intro q
  induction q with
  | zero =>
    intro μ ν F _ _ _ _ _ _
    exact le_of_eq (by simp [stSum])
  | succ q ih =>
    intro μ ν F hμ0 hν0 hμ1 hν1 hle hF
    rw [stSum_succ μ F, stSum_succ ν F]
    have hFa : ∀ a : S, ∀ (f : Fin q → S) (i : Fin q),
        F (Fin.cons a (Function.update f i n0)) ≤ F (Fin.cons a f) := by
      intro a f i
      rw [Fin.cons_update]
      exact hF _ _
    have h1 : ∑ a, μ 0 a * stSum (fun i => μ i.succ) (fun f => F (Fin.cons a f)) ≤
        ∑ a, μ 0 a * stSum (fun i => ν i.succ) (fun f => F (Fin.cons a f)) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (ih (fun i => μ i.succ) (fun i => ν i.succ) (fun f => F (Fin.cons a f))
          (fun i s => hμ0 i.succ s) (fun i s => hν0 i.succ s) (fun i => hμ1 i.succ)
          (fun i => hν1 i.succ) (fun i s hs => hle i.succ s hs) (hFa a)) (hμ0 0 a)
    set T : S → ℚ := fun a => stSum (fun i => ν i.succ) (fun f => F (Fin.cons a f)) with hT
    have hg : ∀ a, T n0 ≤ T a := by
      intro a
      refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg fun i _ => hν0 i.succ _)
      have := hF (Fin.cons a f) 0
      rw [Fin.update_cons_zero] at this
      exact this
    have key : ∑ a, (ν 0 a - μ 0 a) * (T a - T n0) = ∑ a, ν 0 a * T a - ∑ a, μ 0 a * T a := by
      have e : ∀ a, (ν 0 a - μ 0 a) * (T a - T n0) =
          ν 0 a * T a - μ 0 a * T a - (ν 0 a - μ 0 a) * T n0 := fun a => by ring
      simp only [e, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hν1 0, hμ1 0]
      simp
    have hnn : 0 ≤ ∑ a, (ν 0 a - μ 0 a) * (T a - T n0) := by
      refine Finset.sum_nonneg fun a _ => ?_
      by_cases ha : a = n0
      · subst ha; simp
      · exact mul_nonneg (sub_nonneg.2 (hle 0 a ha)) (sub_nonneg.2 (hg a))
    have h2 : ∑ a, μ 0 a * T a ≤ ∑ a, ν 0 a * T a := by linarith
    exact h1.trans h2

end Pure

variable {S : Type} [Fintype S] [DecidableEq S]

theorem box_states {q : ℕ} (H : Fin q → Ticket → Prop) (σ : Ticket → S) (F : (Fin q → S) → ℚ) :
    avg (fun b : Bucket q => Masks.ind (history H b) * F (fun i => σ (b i))) =
      ∑ f : Fin q → S, F f * ∏ i, probability (fun y => H i y ∧ σ y = f i) := by
  classical
  rw [avg_fiber (history H) (fun b i => σ (b i)) F]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  rw [← historyProb]
  refine prob_congr fun b => ?_
  unfold history
  constructor
  · rintro ⟨h1, h2⟩ i
    exact ⟨h1 i, congrFun h2 i⟩
  · intro h
    exact ⟨fun i => (h i).1, funext fun i => (h i).2⟩

theorem prob_states_sum {q : ℕ} (H : Fin q → Ticket → Prop) (σ : Ticket → S) (i : Fin q) :
    ∑ s : S, probability (fun y => H i y ∧ σ y = s) = probability (H i) := by
  classical
  have hp := prob_partition (fun y => H i y) σ (fun _ => True)
  simp only [if_true] at hp
  rw [hp]
  exact prob_congr fun y => by tauto

/-- **Domination over states.** -/
theorem states_dom {q : ℕ} (H : Fin q → Ticket → Prop) (σ : Ticket → S) (F : (Fin q → S) → ℚ)
    (n0 : S) (ν : Fin q → S → ℚ) (hPos : ∀ i, 0 < probability (H i))
    (hν0 : ∀ i s, 0 ≤ ν i s) (hν1 : ∀ i, ∑ s, ν i s = 1)
    (hle : ∀ i s, s ≠ n0 → probability (fun y => H i y ∧ σ y = s) ≤ probability (H i) * ν i s)
    (hF : ∀ f i, F (Function.update f i n0) ≤ F f) :
    avg (fun b : Bucket q => Masks.ind (history H b) * F (fun i => σ (b i))) ≤
      (∏ i, probability (H i)) * stSum ν F := by
  classical
  rw [box_states]
  set μ : Fin q → S → ℚ := fun i s => probability (fun y => H i y ∧ σ y = s) / probability (H i) with hμ
  have hμ0 : ∀ i s, 0 ≤ μ i s := fun i s => div_nonneg (probNN _) (hPos i).le
  have hμ1 : ∀ i, ∑ s, μ i s = 1 := by
    intro i
    simp only [hμ]
    rw [← Finset.sum_div, prob_states_sum, div_self (hPos i).ne']
  have hμle : ∀ i s, s ≠ n0 → μ i s ≤ ν i s := by
    intro i s hs
    simp only [hμ]
    rw [div_le_iff₀ (hPos i)]
    linarith [hle i s hs, mul_comm (probability (H i)) (ν i s)]
  have hd := dom_none n0 q μ ν F hμ0 hν0 hμ1 hν1 hμle hF
  have e : ∀ f : Fin q → S, F f * ∏ i, probability (fun y => H i y ∧ σ y = f i) =
      (∏ i, probability (H i)) * ((∏ i, μ i (f i)) * F f) := by
    intro f
    have : ∏ i, probability (fun y => H i y ∧ σ y = f i) =
        (∏ i, probability (H i)) * ∏ i, μ i (f i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hμ]
      rw [mul_div_cancel₀ _ (hPos i).ne']
    rw [this]; ring
  simp only [e]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hd (Finset.prod_nonneg fun i _ => (hPos i).le)

#print axioms dom_none
#print axioms box_states
#print axioms states_dom
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
