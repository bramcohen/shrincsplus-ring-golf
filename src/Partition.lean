import DirectTable
import Mathlib.Data.Nat.Choose.Sum

namespace Short2755.Primary.PairJoint
open ShrincsGolfCandidate.CodeW Finset

variable {q : ℕ}
abbrev Masks (q : ℕ) := Finset (Fin q)

-- A is the set of left witnesses. Every label outside A and U is a
-- right witness. Every extension by a subset of U is an admissible split.
theorem extensions (w : Masks q → ℚ) (nonneg : ∀ s, 0 ≤ w s)
    (A U : Masks q) (h : Disjoint A U)
    (lower : ∀ s ⊆ U, (1/2:ℚ)^U.card ≤ w (A ∪ s)) :
    1 ≤ ∑ s ∈ (univ : Masks q).powerset, w s := by
  have inj : Set.InjOn (fun s => A ∪ s) ↑U.powerset := by
    intro s hs t ht he
    have hs' : s ⊆ U := mem_powerset.mp hs
    have ht' : t ⊆ U := mem_powerset.mp ht
    change A ∪ s = A ∪ t at he
    ext i
    by_cases ha : i ∈ A
    · have hu := disjoint_left.mp h ha
      exact iff_of_false (fun hi => hu (hs' hi)) (fun hi => hu (ht' hi))
    · simpa [ha] using (show i ∈ A ∪ s ↔ i ∈ A ∪ t by rw [he])
  calc
    1 = ∑ _s ∈ U.powerset, (1/2:ℚ)^U.card := by
      simp [card_powerset]
    _ ≤ ∑ s ∈ U.powerset, w (A ∪ s) :=
      sum_le_sum fun s hs => lower s (mem_powerset.mp hs)
    _ = ∑ t ∈ U.powerset.image (fun s => A ∪ s), w t := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun t _ => mem_powerset.mpr (subset_univ t)) (fun i _ _ => nonneg i)

variable {T H : Type} [Fintype T] [Fintype H]
abbrev Trials (q : ℕ) (T H : Type) := (T × T) × (Fin q → H)
abbrev Left (s : Masks q) (T H : Type) := T × ({i // i ∈ s} → H)
abbrev Right (s : Masks q) (T H : Type) := T × ({i // i ∉ s} → H)

def rearrange (s : Masks q) :
    Trials q T H ≃ (Left s T H × Right s T H) :=
  (Equiv.prodCongr (Equiv.refl (T × T))
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => H))).trans
      (Equiv.prodProdProdComm _ _ _ _)

def partitionCost (q : ℕ) (m n : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (q+1), q.choose j • (m j * n (q-j))

theorem independentParts (p : Trials q T H → ℚ)
    (l : (s : Masks q) → Left s T H → ℚ)
    (r : (s : Masks q) → Right s T H → ℚ)
    (m n : ℕ → ℚ)
    (hl : ∀ s x, 0 ≤ l s x) (hr : ∀ s x, 0 ≤ r s x)
    (lm : ∀ s, umean _ (l s) ≤ m s.card)
    (rm : ∀ s, umean _ (r s) ≤ n (q-s.card))
    (cover : ∀ x, p x ≤ ∑ s ∈ (univ : Masks q).powerset,
      l s (rearrange s x).1 * r s (rearrange s x).2) :
    umean _ p ≤ partitionCost q m n := by
  have eq : partitionCost q m n =
      ∑ s ∈ (univ : Masks q).powerset, m s.card * n (q-s.card) := by
    simpa [partitionCost] using
      (sum_powerset_apply_card (x := (univ : Masks q)) (fun i => m i*n (q-i))).symm
  rw [eq]
  refine (umean_mono cover).trans ?_
  rw [umean_sum]
  refine sum_le_sum fun s _ => ?_
  have e := umean_equiv (rearrange s)
    (fun a : Left s T H × Right s T H => l s a.1 * r s a.2)
  rw [umean_prod_mul] at e
  exact e.trans_le (mul_le_mul (lm s) (rm s) (umean_nonneg (hr s))
    ((umean_nonneg (hl s)).trans (lm s)))

#print axioms extensions
#print axioms independentParts
end Short2755.Primary.PairJoint
