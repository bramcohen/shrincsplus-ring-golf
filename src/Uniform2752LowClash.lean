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

/-- The lows of one address. -/
abbrev Low := Fin (2^119)

theorem lowAtom (z : Low) : pr (fun v : Low => v = z) ≤ 1 / 2^119 := by
  rw [pr_card]
  simp [Fintype.card_fin, Finset.filter_eq']

section Pair
open scoped Classical
variable {γ : Type} [Fintype γ] [DecidableEq γ]

/-- Two distinct addresses have equal lows with probability at most `2^-119`. -/
theorem pairLow (x y : γ) (hxy : x ≠ y) :
    pr (fun h : γ → Low => h y = h x) ≤ 1 / 2^119 := by
  let a : Bool → γ := fun b => if b then y else x
  have ha : Function.Injective a := by
    intro b c
    cases b <;> cases c <;> simp [a, hxy, Ne.symm hxy]
  let B := fun p : Low × Low => p.2 = p.1
  let E := Equiv.boolArrowEquivProd Low
  have hb : Bal (id : Low → Low) := by
    intro r
    have h : univ.filter (fun x => id x = r) = {r} := by ext x; simp
    rw [h, card_singleton, one_mul]
  have hp : pr B ≤ 1 / 2^119 := pr_prod_le _ _ (fun v => lowAtom v)
  rw [← pr_equiv E B] at hp
  exact le_trans (le_of_eq (ex_pull id hb a ha
    (fun f => @ite ℝ (B (E f)) (Classical.propDecidable _) 1 0))) hp
end Pair

/-- One join: the sample space splits as a View `P` and independent lows on the addresses `γ`; the
selected addresses `seen p : I → γ` are determined by the View. -/
structure LowJoin (Ω : Type) where
  γ : Type
  P : Type
  I : Type
  [fγ : Fintype γ]
  [dγ : DecidableEq γ]
  [fP : Fintype P]
  [nP : Nonempty P]
  [fI : Fintype I]
  split : Ω ≃ P × (γ → Low)
  seen : P → I → γ

namespace LowJoin
variable {Ω : Type} [Fintype Ω]

/-- Two distinct selected addresses have the same lows. -/
def clash (j : LowJoin Ω) (o : Ω) : Prop :=
  ∃ x y : j.I, j.seen (j.split o).1 x ≠ j.seen (j.split o).1 y ∧
    (j.split o).2 (j.seen (j.split o).1 y) = (j.split o).2 (j.seen (j.split o).1 x)

/-- The event of one ordered pair of selected addresses. -/
def pairEvent (j : LowJoin Ω) (x y : j.I) (o : Ω) : Prop :=
  j.seen (j.split o).1 x ≠ j.seen (j.split o).1 y ∧
    (j.split o).2 (j.seen (j.split o).1 y) = (j.split o).2 (j.seen (j.split o).1 x)

theorem pair_le (j : LowJoin Ω) (x y : j.I) : pr (j.pairEvent x y) ≤ 1 / 2^119 := by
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
  · exact (pr_mono (fun _ h => h.2)).trans (pairLow _ _ (fun h => e h.symm))

end LowJoin

section Network
variable {Ω : Type} [Fintype Ω]

/-- The union of the clash events of a family of joins. -/
def clash {J : Type} (joins : J → LowJoin Ω) (o : Ω) : Prop := ∃ a, (joins a).clash o

/-- Weighted union over the joins: `Σ_j n_j²` pairs at `2^-119`, no independence across joins. -/
theorem network_low {J : Type} [Fintype J] (joins : J → LowJoin Ω) :
    pr (clash joins) ≤ (∑ a, (Fintype.card (joins a).I : ℝ)^2) / 2^119 := by
  letI : ∀ a, Fintype (joins a).I := fun a => (joins a).fI
  let bad : (Σ a : J, (joins a).I × (joins a).I) → Ω → Prop :=
    fun t => (joins t.1).pairEvent t.2.1 t.2.2
  have u := pr_exists (univ : Finset (Σ a : J, (joins a).I × (joins a).I)) bad (1 / 2^119)
    (fun t _ => LowJoin.pair_le _ _ _)
  refine (pr_mono (fun o ⟨a, x, y, hne, heq⟩ => ?_)).trans (u.trans ?_)
  · exact ⟨⟨a, (x, y)⟩, mem_univ _, hne, heq⟩
  · rw [card_univ, Fintype.card_sigma]
    simp only [Fintype.card_prod]
    push_cast
    apply le_of_eq
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    ring

/-- With bounds `w a` on the numbers of selected addresses. -/
theorem network_low_le {J : Type} [Fintype J] (joins : J → LowJoin Ω) (w : J → ℕ)
    (hw : ∀ a, @Fintype.card (joins a).I (joins a).fI ≤ w a) :
    pr (clash joins) ≤ (∑ a, (w a : ℝ)^2) / 2^119 := by
  refine (network_low joins).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  have h : (@Fintype.card (joins a).I (joins a).fI : ℝ) ≤ w a := by exact_mod_cast hw a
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
  have s2 : ∑ a ∈ R ∪ C ∪ F, (w a : ℝ)^2 ≤
      (∑ a ∈ R, (w a : ℝ)^2) + (∑ a ∈ C, (w a : ℝ)^2) + (∑ a ∈ F, (w a : ℝ)^2) := by
    refine (Finset.sum_union_le (fun _ => by positivity)).trans ?_
    gcongr
    exact Finset.sum_union_le (fun _ => by positivity)
  have bR : (∑ a ∈ R, (w a : ℝ)^2) ≤ R.card * 21976^2 := by
    refine (Finset.sum_le_sum (fun a ha => ?_)).trans (by simp)
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast wR a ha) 2
  have bC : (∑ a ∈ C, (w a : ℝ)^2) ≤ C.card * 4964^2 := by
    refine (Finset.sum_le_sum (fun a ha => ?_)).trans (by simp)
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast wC a ha) 2
  have bF : (∑ a ∈ F, (w a : ℝ)^2) ≤ F.card * 18^2 := by
    refine (Finset.sum_le_sum (fun a ha => ?_)).trans (by simp)
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast wF a ha) 2
  have cR : (R.card : ℝ) ≤ 1 := by exact_mod_cast hR
  have cC : (C.card : ℝ) ≤ 254 := by exact_mod_cast hC
  have cF : (F.card : ℝ) ≤ 1023 := by exact_mod_cast hF
  nlinarith

/-- The tree bound: below `2^-86`. -/
theorem tree_low {J : Type} [Fintype J] [DecidableEq J] (joins : J → LowJoin Ω)
    (R C F : Finset J) (cover : ∀ a, a ∈ R ∨ a ∈ C ∨ a ∈ F)
    (hR : R.card ≤ 1) (hC : C.card ≤ 254) (hF : F.card ≤ 1023)
    (wR : ∀ a ∈ R, @Fintype.card (joins a).I (joins a).fI ≤ 21976)
    (wC : ∀ a ∈ C, @Fintype.card (joins a).I (joins a).fI ≤ 4964)
    (wF : ∀ a ∈ F, @Fintype.card (joins a).I (joins a).fI ≤ 18) :
    pr (clash joins) ≤ 1 / 2^86 := by
  refine (network_low_le joins (fun a => @Fintype.card (joins a).I (joins a).fI)
    (fun _ => le_rfl)).trans ?_
  have s := sumsq_tree (fun a => @Fintype.card (joins a).I (joins a).fI) R C F cover hR hC hF
    wR wC wF
  calc (∑ a, ((@Fintype.card (joins a).I (joins a).fI : ℕ) : ℝ)^2) / 2^119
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
