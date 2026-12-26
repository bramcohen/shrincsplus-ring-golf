import Uniform2752FinalPHistoryCard
import Uniform2752FinalPCstDefsV2
import Uniform2752FinalPDarkSurvival44

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart in the old work): cardinality bounds for the version-2 histories,
from the A43 note section 2.3: `pinned4Card` (`S.card <= 2^40`), `QuietSurvivorLink`,
`darkCert`, `width_pos`, `quietHistoryCard_eleven` (`S.card <= 39/40 (u-1) 2^44`) and
`coupledPairCard_eleven` (`sum |A p| |B p| <= 39/40 (u-1) 2^44 2^40`).
Changes from the note: (1) the survivor link `quietHistoryCard_le_darkSurvivorsMax`, which has no
proof (paper only, the 2049-offset deficit invariant), is the named hypothesis `QuietSurvivorLink k`
of the two `..._eleven` theorems; `DarkSurvival44` supplies only the arithmetic, here
`darkCert` by one `decide +kernel` over `Fin 3`; (2) in `coupledPairCard_eleven` the injectivity
step uses `Reentry.canonical` (key and the 44 route directions determine the core), which replaces
the note's `hdir i.val i.isLt` step.
The hypotheses are jointly satisfiable: `QuietSurvivorLink k` holds as soon as the paper bound does
(an independent count over all roots and 304 direction words peaks at 0.9734, 0.9728, 0.9721,
below the certified 0.97449, 0.97380, 0.97311); `Pinned4` and `CoupledPair4` are satisfiable by
single off-root helpers. -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths
open scoped Classical BigOperators NNRat
noncomputable section

/-- [NEW] `Pinned4` cardinality at any block `j`: `S.card ≤ 2^40` (`card_le_keys` at `HistoryCard:32`). -/
theorem pinned4Card (k : Fin 3) (z : Reentry.Core k) (j : ℕ) (S : Finset (Reentry.Core k))
    (hP : Pinned4 k z j S) :
    (S.card : ℚ≥0) ≤ (2 : ℚ≥0) ^ 40 := by
  have h1 := card_le_keys (Reentry.routeOf k) Reentry.blank S 4 ((2 : ℚ) ^ 40) hP.2.1
  have hone : ((S.image (Reentry.blank : Reentry.Core k → Unit)).card : ℚ) ≤ 1 := by
    exact_mod_cast (card_le_one.mpr fun _ _ _ _ => rfl)
  have h2 : (S.card : ℚ) ≤ 1 * (2 : ℚ) ^ 40 :=
    h1.trans (mul_le_mul_of_nonneg_right hone (by positivity))
  rw [one_mul] at h2
  exact_mod_cast h2

/-- [NEW] The survivor link (paper only: the 2049-site deficit invariant of the A43 note, 4.2):
every `QuietHistory` set at `j = 11` has at most `DarkSurvival44.darkSurvivorsMax` elements.
It is a hypothesis below, not a theorem; `DarkSurvival44` proves only the arithmetic of the bound. -/
def QuietSurvivorLink (k : Fin 3) : Prop :=
  ∀ (z : Reentry.Core k) (S : Finset (Reentry.Core k)), QuietHistory k z 11 S →
    S.card ≤ DarkSurvival44.darkSurvivorsMax (Event.width k) (7 - k.val)

/-- The three kernel-checked certificates of `DarkSurvival44`, uniformly in `k`. -/
theorem darkCert (k : Fin 3) :
    40 * DarkSurvival44.darkSurvivorsMax (Event.width k) (7 - k.val) ≤
      39 * (Event.width k - 1) * 2 ^ 44 := by
  revert k
  decide +kernel

theorem width_pos (k : Fin 3) : 1 ≤ Event.width k := by
  revert k
  decide +kernel

theorem quietHistoryCard_eleven (k : Fin 3) (hlink : QuietSurvivorLink k)
    (z : Reentry.Core k) (S : Finset (Reentry.Core k))
    (hQ : QuietHistory k z 11 S) :
    (S.card : ℚ≥0) ≤ (39 / 40 : ℚ≥0) * ((Event.width k - 1 : ℕ) : ℚ≥0) * (2 : ℚ≥0) ^ 44 := by
  have hmax := hlink z S hQ
  have h40 : 40 * S.card ≤ 39 * (Event.width k - 1) * 2 ^ 44 :=
    (Nat.mul_le_mul_left 40 hmax).trans (darkCert k)
  have hq : (40 : ℚ) * (S.card : ℚ) ≤ 39 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44 := by
    exact_mod_cast h40
  have hw := width_pos k
  rw [Nat.cast_sub hw, Nat.cast_one] at hq
  rw [← NNRat.coe_le_coe]
  push_cast at hq ⊢
  linarith

/-- [NEW] Tight `CoupledPair4` cardinality at `j = 11` (answering `10:46Z` item (5)):
each `B p₄` has `(B p₄).card ≤ 2^40`, while the `p₄`-fibers `A p₄` are pairwise disjoint
(`p₄ = (x.1, read (routeOf k x) 0 4)`) and their union `univ.biUnion A` is a `QuietHistory`
set at `j = 11` (when nonempty), giving `∑ p₄, |A p₄| * |B p₄| ≤ (39/40) * (u - 1) * 2^44 * 2^40`. -/
theorem coupledPairCard_eleven (k : Fin 3) (hlink : QuietSurvivorLink k) (z : Reentry.Core k)
    (A B : Reentry.Prefix4 k → Finset (Reentry.Core k))
    (hC : CoupledPair4 k z 11 A B) :
    (∑ p₄ : Reentry.Prefix4 k, ((A p₄).card : ℚ≥0) * ((B p₄).card : ℚ≥0)) ≤
      (39 / 40 : ℚ≥0) * ((Event.width k - 1 : ℕ) : ℚ≥0) * (2 : ℚ≥0) ^ 44 * (2 : ℚ≥0) ^ 40 := by
  have hB : ∀ p₄ : Reentry.Prefix4 k, ((B p₄).card : ℚ≥0) ≤ (2 : ℚ≥0) ^ 40 := by
    intro p₄
    have h1 := card_le_keys (Reentry.routeOf k) Reentry.blank (B p₄) 4 ((2 : ℚ) ^ 40) (hC.2 p₄).2.2.1
    have hone : (((B p₄).image (Reentry.blank : Reentry.Core k → Unit)).card : ℚ) ≤ 1 := by
      exact_mod_cast (card_le_one.mpr fun _ _ _ _ => rfl)
    have h2 : ((B p₄).card : ℚ) ≤ (2 : ℚ) ^ 40 := by
      simpa using h1.trans (mul_le_mul_of_nonneg_right hone (by positivity))
    exact_mod_cast h2
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Reentry.Prefix4 k))) A := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    have e₁ := (hC.2 p₁).2.2.2.1 x hx₁
    have e₂ := (hC.2 p₂).2.2.2.1 x hx₂
    exact Prod.ext (e₁.1.symm.trans e₂.1) (e₁.2.1.symm.trans e₂.2.1)
  let U := univ.biUnion A
  obtain ⟨p₀, hpA, _⟩ := hC.1
  have hU_ne : U.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hpA
    exact ⟨x₀, mem_biUnion.mpr ⟨p₀, mem_univ p₀, hx₀⟩⟩
  have hU_quiet : QuietHistory k z 11 U := by
    refine ⟨hU_ne, Reentry.injectionSparse (Reentry.routeOf k) ?_, ?_⟩
    · intro x _ y _ hfst hdir
      exact (Reentry.canonical k).2 x y hfst hdir
    · intro x hx
      obtain ⟨p₄, _, hxp⟩ := mem_biUnion.mp hx
      have hx_prop := (hC.2 p₄).2.2.2.1 x hxp
      have hp_ne : p₄.1 ≠ z.1 := by
        intro heq
        rw [((hC.2 p₄).1 heq).1] at hxp
        exact notMem_empty x hxp
      exact ⟨hx_prop.1.trans_ne hp_ne, hx_prop.2.2.1, hx_prop.2.2.2⟩
  calc ∑ p₄ : Reentry.Prefix4 k, ((A p₄).card : ℚ≥0) * ((B p₄).card : ℚ≥0)
      ≤ ∑ p₄ : Reentry.Prefix4 k, ((A p₄).card : ℚ≥0) * (2 : ℚ≥0) ^ 40 :=
        sum_le_sum fun p₄ _ => mul_le_mul_of_nonneg_left (hB p₄) (by positivity)
    _ = (∑ p₄ : Reentry.Prefix4 k, ((A p₄).card : ℚ≥0)) * (2 : ℚ≥0) ^ 40 := by rw [← sum_mul]
    _ = (U.card : ℚ≥0) * (2 : ℚ≥0) ^ 40 := by
        rw [show U.card = ∑ p₄ ∈ univ, (A p₄).card from card_biUnion hdisj, Nat.cast_sum]
    _ ≤ ((39 / 40 : ℚ≥0) * ((Event.width k - 1 : ℕ) : ℚ≥0) * (2 : ℚ≥0) ^ 44) * (2 : ℚ≥0) ^ 40 :=
        mul_le_mul_of_nonneg_right (quietHistoryCard_eleven k hlink z U hU_quiet) (by positivity)
#print axioms pinned4Card
#print axioms darkCert
#print axioms quietHistoryCard_eleven
#print axioms coupledPairCard_eleven
end
end Uniform2754.ChainDetailed.Product
