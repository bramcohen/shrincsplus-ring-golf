import Uniform2752LowClashLink

/-! Draft, not built. `JoinTails.Cover.other` for ALL joins of a lower tree through the low route.

Inputs, all on main (names exact): `LowClash.clash`, `LowClash.network_low`, `LowClash.sumsq_tree`,
`Reads.lowJoin/_mod/_card`, `Reads.realClash`, `Reads.realClash_imp`, `Packed`, `Reads.cover`,
`LowClash.width_by_depth/root_mem/sites_card_le/site_root_unique` (LowClashLink),
`Trees.sites`, `Trees.charges`, `Trees.groupCount`.

Charged joins (`Trees.sites i`, 255/247/255) are `Reads`; the full joins (modulus 1, not sites, no
shortage) are an arbitrary finite family `full : Φ → LowJoin Ω (M f)` with at most 1023 members
and at most 18 selected addresses each (hypotheses, per image). The weights add:
`(21976^2 + 254 * 4964^2 + 1023 * 18^2) / 2^119 < 2^-86`. Every modulus stays abstract (`N`,
`2^pool.width`); the only numerals evaluated are the natural/real constants in `sumsq` and `33`.

Not covered here (stated precisely): (1) owner row 0 is not a `Cover.other`; it enters
`FreshRetry.owner_loss` through `OwnerLow.owner_loss_low` (branch amine-ownerlow), unchanged;
the top is not a join of the three lower trees. (2) `covers`: that a failure of the actual event
outside short/incomplete is a distinct-address equality of packed values at a charged join
(`Reads.realClash`) or an event implying a low clash at a full join (`realFull`), per consumer.
(3) `Φ`, `hΦ`, `hw`: the full joins' `LowJoin` family and their counts. -/

namespace Uniform2752.LowClash
open Uniform2752.JoinTails Uniform2752.Trees Finset ShrincsGolfCandidate.Match
set_option autoImplicit false
noncomputable section
open scoped Classical

/-- The full joins of tree `i` number at most `1023`. -/
theorem full_count_le : ∀ i : Fin 3, groupCount i - charges i ≤ 1023 := by
  decide +kernel

/-- Partition of the charged sites: depth 0 (the root) and the rest. -/
theorem sites_split (i : Fin 3) :
    ∃ R C : Finset (sites i), (∀ a, a ∈ R ∨ a ∈ C) ∧ R.card ≤ 1 ∧ C.card ≤ 254 ∧
      (∀ a ∈ R, a.val.1 = 0) ∧ (∀ a ∈ C, a.val.1 ≠ 0) := by
  refine ⟨univ.filter (fun a : sites i => a.val.1 = 0),
    univ.filter (fun a : sites i => a.val.1 ≠ 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    by_cases h : a.val.1 = 0 <;> simp [h]
  · refine card_le_one.mpr ?_
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact Subtype.ext (site_root_unique _ _ ha hb)
  · let o : sites i := ⟨_, root_mem i⟩
    have sub : univ.filter (fun a : sites i => a.val.1 ≠ 0) ⊆ univ.erase o := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      refine mem_erase.mpr ⟨fun e => ha ?_, mem_univ _⟩
      rw [e]
    have h1 := (card_le_card sub).trans_eq (card_erase_of_mem (mem_univ o))
    rw [card_univ, Fintype.card_coe] at h1
    have h2 := sites_card_le i
    omega
  · intro a ha
    simpa using ha
  · intro a ha
    simpa using ha

section All
variable {X : Type} [Fintype X] [DecidableEq X] (i : Fin 3)
  {Φ : Type} [Fintype Φ] {M : Φ → ℕ}

/-- All joins as one family indexed by `sites i ⊕ Φ`. -/
def allJoins (x : (j : sites i) → Reads X i j.val.1) (full : (f : Φ) → LowJoin (X → BitVec 256) (M f)) :
    (a : sites i ⊕ Φ) → LowJoin (X → BitVec 256)
      (Sum.elim (fun j : sites i => 2 ^ (x j).pool.width) M a)
  | Sum.inl j => (x j).lowJoin
  | Sum.inr f => full f

/-- `(21976^2 + 254 * 4964^2 + 1023 * 18^2) / 2^119 < 2^-86` over all joins of a tree. -/
theorem tree_low_all (x : (j : sites i) → Reads X i j.val.1)
    (full : (f : Φ) → LowJoin (X → BitVec 256) (M f)) (hM : ∀ f, 2 ^ 119 ≤ M f)
    (hΦ : Fintype.card Φ ≤ 1023) (hw : ∀ f, Fintype.card (full f).I ≤ 18) :
    pr (clash (allJoins i x full)) ≤ 1 / 2 ^ 86 := by
  have hMall : ∀ a, 2 ^ 119 ≤ Sum.elim (fun j : sites i => 2 ^ (x j).pool.width) M a := by
    intro a
    cases a with
    | inl j => exact (x j).lowJoin_mod
    | inr f => exact hM f
  refine (network_low (allJoins i x full) hMall).trans ?_
  rw [Fintype.sum_sum_type]
  obtain ⟨R, C, cov, hR, hC, rR, rC⟩ := sites_split i
  have hS : (∑ j : sites i, ((Fintype.card (x j).lowJoin.I : ℕ) : ℝ) ^ 2) ≤ 6742165212 := by
    refine sumsq_tree (fun j : sites i => Fintype.card (x j).lowJoin.I) R C ∅
      (fun a => (cov a).imp id Or.inl) hR hC (by simp) ?_ ?_ ?_
    · intro a ha
      rw [(x a).lowJoin_card]
      exact (width_by_depth i a.val.1).1 (rR a ha)
    · intro a ha
      rw [(x a).lowJoin_card]
      exact (width_by_depth i a.val.1).2 (rC a ha)
    · intro a ha
      exact absurd ha (Finset.notMem_empty a)
  have hF : (∑ f : Φ, ((Fintype.card (full f).I : ℕ) : ℝ) ^ 2) ≤ 1023 * 18 ^ 2 := by
    calc (∑ f : Φ, ((Fintype.card (full f).I : ℕ) : ℝ) ^ 2)
        ≤ ∑ _f : Φ, ((18 : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun f _ =>
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hw f) 2
      _ = (Fintype.card Φ : ℝ) * 18 ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring
      _ ≤ 1023 * 18 ^ 2 := by
          have : (Fintype.card Φ : ℝ) ≤ 1023 := by exact_mod_cast hΦ
          gcongr
  have hsum : (∑ j : sites i, ((Fintype.card (allJoins i x full (Sum.inl j)).I : ℕ) : ℝ) ^ 2) +
      (∑ f : Φ, ((Fintype.card (allJoins i x full (Sum.inr f)).I : ℕ) : ℝ) ^ 2) ≤ 2 ^ 33 := by
    have h1 : (∑ j : sites i, ((Fintype.card (allJoins i x full (Sum.inl j)).I : ℕ) : ℝ) ^ 2) ≤
        6742165212 := hS
    have h2 : (∑ f : Φ, ((Fintype.card (allJoins i x full (Sum.inr f)).I : ℕ) : ℝ) ^ 2) ≤
        1023 * 18 ^ 2 := hF
    have h3 : (6742165212 : ℝ) + 1023 * 18 ^ 2 ≤ 2 ^ 33 := by norm_num
    linarith
  have e : (2 : ℝ) ^ 119 = 2 ^ 33 * 2 ^ 86 := by rw [← pow_add]
  calc _ ≤ (2 : ℝ) ^ 33 / 2 ^ 119 := div_le_div_of_nonneg_right hsum (by positivity)
    _ = 1 / 2 ^ 86 := by rw [e]; field_simp

/-- `Cover.other` over all joins of lower tree `i`: the charged sites are `Trees.sites i`, the
other joins are the full family `full`. `realFull` is the actual event at the full joins; it must
imply a low clash there. -/
def coverOfLowAll (x : (j : sites i) → Reads X i j.val.1)
    (full : (f : Φ) → LowJoin (X → BitVec 256) (M f)) (hM : ∀ f, 2 ^ 119 ≤ M f)
    (hΦ : Fintype.card Φ ≤ 1023) (hw : ∀ f, Fintype.card (full f).I ≤ 18)
    (val : (j : sites i) → (X → BitVec 256) → Fin (x j).pool.count → ℕ)
    (hp : ∀ j, Packed (x j) (val j))
    (realFull : (X → BitVec 256) → Prop) (hfull : ∀ g, realFull g → ∃ f, (full f).clash g)
    (fail : (X → BitVec 256) → Prop)
    (covers : ∀ g, fail g → (∃ j, (x j).short g) ∨
      ((∃ j, (x j).realClash (val j) g) ∨ realFull g)) :
    Cover i fail :=
  Reads.cover (sites i) x fail (fun g => (∃ j, (x j).realClash (val j) g) ∨ realFull g)
    ((pr_mono (fun g h => by
      rcases h with ⟨j, hj⟩ | hf
      · exact ⟨Sum.inl j, (x j).realClash_imp (hp j) g hj⟩
      · obtain ⟨f, hf'⟩ := hfull g hf
        exact ⟨Sum.inr f, hf'⟩)).trans (tree_low_all i x full hM hΦ hw))
    covers

end All

#print axioms full_count_le
#print axioms sites_split
#print axioms tree_low_all
#print axioms coverOfLowAll

end
end Uniform2752.LowClash
