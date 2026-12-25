import Uniform2752Clash

/-! The clash of the low 119 bits, counted by selected addresses.

Per site: the sample space splits as a `View` (everything above the low 119 bits, and anything else
that does not depend on the lows) and independent uniform lows, one per address. The selected
addresses are determined by the View alone. Two distinct selected addresses agree on the lows with
probability at most `n² / 2^119` (a union over the `n * n` ordered pairs, each at `2^-119`).
Over the joins of one tree the weights add: `Σ_j n_j²`, with no independence across joins.

Named hypotheses (not proved here): (a) the projection from the actual limb to the low 119 bits
(a distinct-address clash of the actual event implies that the lows agree); (b) the selected
addresses use only the View, no freshness of high residues. -/

namespace Uniform2752.LowClash
open ShrincsGolfCandidate.Match Uniform2752.Clash Finset
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

theorem lowAtom (N : ℕ) (z : Fin N) : pr (fun v : Fin N => v = z) ≤ 1 / (N : ℝ) := by
  rw [pr_card]
  simp [Fintype.card_fin, Finset.filter_eq']

section Pair
open scoped Classical
variable {γ : Type} [Fintype γ] [DecidableEq γ]

/-- Two distinct addresses have equal values in `Fin N` with probability at most `1/N`. `N` stays
abstract: the kernel must never unfold `Fin (2^119)`. -/
theorem pairLow (N : ℕ) (hN : 0 < N) (x y : γ) (hxy : x ≠ y) :
    pr (fun h : γ → Fin N => h y = h x) ≤ 1 / (N : ℝ) := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let a : Bool → γ := fun b => if b then y else x
  have ha : Function.Injective a := by
    intro b c
    cases b <;> cases c <;> simp [a, hxy, Ne.symm hxy]
  let B := fun p : Fin N × Fin N => p.2 = p.1
  let E := Equiv.boolArrowEquivProd (Fin N)
  have hb : Bal (id : Fin N → Fin N) := by
    intro r
    have h : univ.filter (fun x => id x = r) = {r} := by ext x; simp
    rw [h, card_singleton, one_mul]
  have hp : pr B ≤ 1 / (N : ℝ) := pr_prod_le _ _ (fun v => lowAtom N v)
  rw [← pr_equiv E B] at hp
  exact le_trans (le_of_eq (ex_pull id hb a ha
    (fun f => @ite ℝ (B (E f)) (Classical.propDecidable _) 1 0))) hp
end Pair

/-- One join: the sample space splits as a View `P` and independent lows on the addresses `γ`; the
selected addresses `seen p : I → γ` are determined by the View. -/
structure LowJoin (Ω : Type) (N : ℕ) where
  γ : Type
  P : Type
  I : Type
  [fγ : Fintype γ]
  [dγ : DecidableEq γ]
  [fP : Fintype P]
  [nP : Nonempty P]
  [fI : Fintype I]
  split : Ω ≃ P × (γ → Fin N)
  seen : P → I → γ

attribute [instance] LowJoin.fγ LowJoin.dγ LowJoin.fP LowJoin.nP LowJoin.fI

namespace LowJoin
variable {Ω : Type} [Fintype Ω] {N : ℕ}

/-- Two distinct selected addresses have the same lows. -/
def clash (j : LowJoin Ω N) (o : Ω) : Prop :=
  ∃ x y : j.I, j.seen (j.split o).1 x ≠ j.seen (j.split o).1 y ∧
    (j.split o).2 (j.seen (j.split o).1 y) = (j.split o).2 (j.seen (j.split o).1 x)

/-- The event of one ordered pair of selected addresses. -/
def pairEvent (j : LowJoin Ω N) (x y : j.I) (o : Ω) : Prop :=
  j.seen (j.split o).1 x ≠ j.seen (j.split o).1 y ∧
    (j.split o).2 (j.seen (j.split o).1 y) = (j.split o).2 (j.seen (j.split o).1 x)

theorem pair_le (j : LowJoin Ω N) (hN : 2^119 ≤ N) (x y : j.I) :
    pr (j.pairEvent x y) ≤ 1 / 2^119 := by
  letI := j.fγ
  letI := j.dγ
  letI := j.fP
  haveI := j.nP
  letI := j.fI
  rw [← pr_equiv j.split.symm (j.pairEvent x y)]
  apply pr_prod_le
  intro p
  simp only [pairEvent, Equiv.apply_symm_apply]
  by_cases e : j.seen p x = j.seen p y
  · simp [e, pr]
  · refine (pr_mono (fun _ h => h.2)).trans ((pairLow N (Nat.lt_of_lt_of_le (Nat.two_pow_pos 119) hN) _ _ e).trans ?_)
    have h2 : ((2^119 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h3 : (0 : ℝ) < 2^119 := by positivity
    calc 1 / (N : ℝ) ≤ 1 / ((2^119 : ℕ) : ℝ) := one_div_le_one_div_of_le (by positivity) h2
      _ = 1 / 2^119 := by push_cast; ring

end LowJoin

section Network
variable {Ω : Type} [Fintype Ω]

/-- The union of the clash events of a family of joins. -/
def clash {J : Type} {M : J → ℕ} (joins : (a : J) → LowJoin Ω (M a)) (o : Ω) : Prop :=
  ∃ a, (joins a).clash o

/-- Weighted union over the joins: `Σ_j n_j²` pairs at `2^-119`, no independence across joins. -/
theorem network_low {J : Type} [Fintype J] {M : J → ℕ} (joins : (a : J) → LowJoin Ω (M a))
    (hM : ∀ a, 2^119 ≤ M a) :
    pr (clash joins) ≤ (∑ a, (Fintype.card (joins a).I : ℝ)^2) / 2^119 := by
  let bad : (Σ a : J, (joins a).I × (joins a).I) → Ω → Prop :=
    fun t => (joins t.1).pairEvent t.2.1 t.2.2
  have u := pr_exists (univ : Finset (Σ a : J, (joins a).I × (joins a).I)) bad (1 / 2^119)
    (fun t _ => LowJoin.pair_le _ (hM _) _ _)
  have h1 : pr (clash joins) ≤ pr (fun o => ∃ t ∈ (univ : Finset (Σ a : J, (joins a).I × (joins a).I)),
      bad t o) :=
    pr_mono (fun o ⟨a, x, y, hne, heq⟩ => ⟨⟨a, (x, y)⟩, mem_univ _, hne, heq⟩)
  refine h1.trans (u.trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_sigma]
  simp only [Fintype.card_prod]
  push_cast
  rw [Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- With bounds `w a` on the numbers of selected addresses. -/
theorem network_low_le {J : Type} [Fintype J] {M : J → ℕ} (joins : (a : J) → LowJoin Ω (M a))
    (hM : ∀ a, 2^119 ≤ M a) (w : J → ℕ)
    (hw : ∀ a, Fintype.card (joins a).I ≤ w a) :
    pr (clash joins) ≤ (∑ a, (w a : ℝ)^2) / 2^119 := by
  refine (network_low joins hM).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  have h : (Fintype.card (joins a).I : ℝ) ≤ w a := by exact_mod_cast hw a
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 2

/-- The weights of a tree: one root with at most `21976` addresses, at most `254` charged joins with
at most `4964`, at most `1023` full joins with at most `18`. -/
theorem sumsq_tree {J : Type} [Fintype J] [DecidableEq J] (w : J → ℕ)
    (R C F : Finset J) (cover : ∀ a, a ∈ R ∨ a ∈ C ∨ a ∈ F)
    (hR : R.card ≤ 1) (hC : C.card ≤ 254) (hF : F.card ≤ 1023)
    (wR : ∀ a ∈ R, w a ≤ 21976) (wC : ∀ a ∈ C, w a ≤ 4964) (wF : ∀ a ∈ F, w a ≤ 18) :
    (∑ a, (w a : ℝ)^2) ≤ 6742165212 := by
  have hsub : (univ : Finset J) ⊆ R ∪ C ∪ F := by
    intro a _
    rcases cover a with h | h | h <;> simp [h]
  have s1 : (∑ a, (w a : ℝ)^2) ≤ ∑ a ∈ R ∪ C ∪ F, (w a : ℝ)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have U : ∀ s t : Finset J, ∑ a ∈ s ∪ t, (w a : ℝ)^2 ≤ ∑ a ∈ s, (w a : ℝ)^2 + ∑ a ∈ t, (w a : ℝ)^2 := by
    intro s t
    have e := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun a => (w a : ℝ)^2)
    have h0 : 0 ≤ ∑ a ∈ s ∩ t, (w a : ℝ)^2 := Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  have s2 : ∑ a ∈ R ∪ C ∪ F, (w a : ℝ)^2 ≤
      (∑ a ∈ R, (w a : ℝ)^2) + (∑ a ∈ C, (w a : ℝ)^2) + (∑ a ∈ F, (w a : ℝ)^2) := by
    linarith [U (R ∪ C) F, U R C]
  have bR : (∑ a ∈ R, (w a : ℝ)^2) ≤ R.card * 21976^2 := by
    refine (Finset.sum_le_sum (fun a ha => ?_)).trans (le_of_eq (by first | simp | rw [Finset.sum_const, nsmul_eq_mul] | rfl))
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast wR a ha) 2
  have bC : (∑ a ∈ C, (w a : ℝ)^2) ≤ C.card * 4964^2 := by
    refine (Finset.sum_le_sum (fun a ha => ?_)).trans (le_of_eq (by first | simp | rw [Finset.sum_const, nsmul_eq_mul] | rfl))
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast wC a ha) 2
  have bF : (∑ a ∈ F, (w a : ℝ)^2) ≤ F.card * 18^2 := by
    refine (Finset.sum_le_sum (fun a ha => ?_)).trans (le_of_eq (by first | simp | rw [Finset.sum_const, nsmul_eq_mul] | rfl))
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast wF a ha) 2
  have cR : (R.card : ℝ) ≤ 1 := by exact_mod_cast hR
  have cC : (C.card : ℝ) ≤ 254 := by exact_mod_cast hC
  have cF : (F.card : ℝ) ≤ 1023 := by exact_mod_cast hF
  nlinarith

/-- The tree bound: below `2^-86`. -/
theorem tree_low {J : Type} [Fintype J] [DecidableEq J] {M : J → ℕ}
    (joins : (a : J) → LowJoin Ω (M a)) (hM : ∀ a, 2^119 ≤ M a)
    (R C F : Finset J) (cover : ∀ a, a ∈ R ∨ a ∈ C ∨ a ∈ F)
    (hR : R.card ≤ 1) (hC : C.card ≤ 254) (hF : F.card ≤ 1023)
    (wR : ∀ a ∈ R, Fintype.card (joins a).I ≤ 21976)
    (wC : ∀ a ∈ C, Fintype.card (joins a).I ≤ 4964)
    (wF : ∀ a ∈ F, Fintype.card (joins a).I ≤ 18) :
    pr (clash joins) ≤ 1 / 2^86 := by
  refine (network_low_le joins hM (fun a => Fintype.card (joins a).I) (fun _ => le_rfl)).trans ?_
  have s := sumsq_tree (fun a => Fintype.card (joins a).I) R C F cover hR hC hF wR wC wF
  calc (∑ a, ((Fintype.card (joins a).I : ℕ) : ℝ)^2) / 2^119
      ≤ 6742165212 / 2^119 := div_le_div_of_nonneg_right s (by positivity)
    _ ≤ 1 / 2^86 := by norm_num

end Network

end

#print axioms lowAtom
#print axioms pairLow
#print axioms LowJoin.pair_le
#print axioms network_low
#print axioms network_low_le
#print axioms sumsq_tree
#print axioms tree_low

end Uniform2752.LowClash
