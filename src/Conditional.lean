import Partition
namespace Short2755.Primary.PairJoint
open ShrincsGolfCandidate.CodeW Finset
set_option maxHeartbeats 2000000

variable {q : ℕ} {T H : Type} [Fintype T] [Fintype H]
-- A gap can depend on the entire first list. Dominate the conditional
-- right mean uniformly over every realized first list.
theorem conditionalParts (p : Trials q T H → ℚ)
    (l : (s : Masks q) → Left s T H → ℚ)
    (r : (s : Masks q) → Left s T H → Right s T H → ℚ)
    (m n : ℕ → ℚ)
    (hl : ∀ s x, 0 ≤ l s x) (hn : ∀ i, 0 ≤ n i)
    (lm : ∀ s, umean _ (l s) ≤ m s.card)
    (rm : ∀ s x, umean _ (r s x) ≤ n (q-s.card))
    (cover : ∀ x, p x ≤ ∑ s ∈ (univ : Masks q).powerset,
      l s (rearrange s x).1 * r s (rearrange s x).1 (rearrange s x).2) :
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
    (fun a : Left s T H × Right s T H => l s a.1 * r s a.1 a.2)
  rw [umean_prod (A := Left s T H) (B := Right s T H)] at e
  refine e.trans_le ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (lm s) (hn (q-s.card)))
  rw [← umean_mul_right]
  apply umean_mono
  intro a
  simp only [umean_mul_left]
  exact mul_le_mul_of_nonneg_left (rm s a) (hl s a)

-- Translation by a fixed target suffix permutes the round-2 residues.
theorem position_inj (d : ℕ) : Function.Injective
    (fun x : ZMod 2049 => 8*x + d) := by
  intro x y e
  have h : (8:ZMod 2049)*x = 8*y := add_right_cancel e
  have inv : (1793:ZMod 2049)*8 = 1 := by decide +kernel
  calc
    x = 1793*(8*x) := by rw [← mul_assoc,inv,one_mul]
    _ = y := by rw [h,← mul_assoc,inv,one_mul]

def touches (p : ℕ) : Bool :=
  [2,4,8].any fun d =>
    let a := (p / (8/d)) % 2049
    let b := ((p / (8/d)) ^^^ 1) % 2049
    decide (a < d ∨ b < d)

-- Toggle the bit before reduction. Check at most eleven possible
-- target owners per fixed packed helper digit.
theorem eleven (v : ℕ) (hv : v < 8) :
    ((List.range 2049).filter (fun i => touches (8*i+v))).length = 11 := by
  interval_cases v <;> decide +kernel

theorem contactUnion (labels : Finset ℕ) (hits : ℕ → Finset ℕ)
    (cap : ∀ i ∈ labels, (hits i).card ≤ 11) :
    (labels.biUnion hits).card ≤ 11*labels.card := by
  apply card_biUnion_le.trans
  simpa [mul_comm] using sum_le_sum cap
#print axioms conditionalParts
#print axioms position_inj
#print axioms eleven
#print axioms contactUnion
end Short2755.Primary.PairJoint
