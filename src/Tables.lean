import Refine
open ShrincsGolfCandidate.CodeW
namespace Aligned
attribute [local instance 10] Classical.propDecidable
variable {U q : ℕ} {m a b : ℚ}
noncomputable def path [NeZero U] (S : Set Choice) (p : Pth U) :=
  umean (Fin 4 × ((r : Fin 15) → Fin (roundN r))) fun x =>
    if mainPart U S (ofPath p x.1 x.2) then (1:ℚ) else 0
noncomputable def mass (U : ℕ) (S : Set Choice) :=
  umean Choice fun t => if mainPart U S t then (1:ℚ) else 0
noncomputable def trueMass (U : ℕ) (S : Set Choice) :=
  umean Choice fun t => if full U S t then (1:ℚ) else 0

theorem indicator {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1:ℚ) else 0) ≤ if q then 1 else 0 := by
  split_ifs with hp hq <;> norm_num
  tauto

theorem pathBound [NeZero U] (S : Set Choice) (p : Pth U) :
    0 ≤ path S p ∧ path S p ≤ pathCov U S p := by
  constructor
  · apply umean_nonneg; intro i; split <;> norm_num
  · apply umean_mono; intro i; exact indicator And.right

theorem meanTransfer (h : MeanLe U q m) : avgSig q (mass U) ≤ m := by
  refine le_trans ?_ h
  apply umean_mono
  intro H
  apply umean_mono
  intro t
  exact indicator And.right

theorem fullTransfer (q U : ℕ) : avgSig q (trueMass U) ≤ avgSig q (covTrue U) := by
  apply umean_mono
  intro H
  apply umean_mono
  intro t
  exact indicator projectFull

theorem pairTransfer [NeZero U] (h : PairLe U q b) :
    avgSig q (fun S => umean (Pth U) fun p =>
      ∑ p' : Pth U, if p' = p then 0 else path S p * path S p') ≤ b := by
  refine le_trans ?_ h
  apply umean_mono; intro H
  apply umean_mono; intro p
  apply Finset.sum_le_sum; intro p' _
  split
  · exact le_rfl
  · have h₁ := pathBound (Set.range H) p
    have h₂ := pathBound (Set.range H) p'
    exact mul_le_mul h₁.2 h₂.2 h₂.1 (h₁.1.trans h₁.2)

theorem pathTransfer [NeZero U] (h : PathLe U q a b) :
    ∃ heavy : (Fin q → Choice) → Pth U → Prop,
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p =>
      if heavy H p then path (Set.range H) p else 0) ≤ a ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p =>
      if heavy H p then 0 else path (Set.range H) p ^ 2) ≤ b := by
  obtain ⟨f,h₁,h₂⟩ := h
  refine ⟨f,le_trans ?_ h₁,le_trans ?_ h₂⟩
  · apply umean_mono; intro H; apply umean_mono; intro p
    split
    · exact (pathBound _ _).2
    · exact le_rfl
  · apply umean_mono; intro H; apply umean_mono; intro p
    split
    · exact le_rfl
    · have hp := pathBound (Set.range H) p
      exact pow_le_pow_left₀ hp.1 hp.2 2

theorem gapTransfer (S : Set Choice) (U : ℕ) :
    (umean Choice fun t => if full U S t ∧ ¬mainPart U S t then (1:ℚ) else 0) ≤
    (umean Choice fun t => if covered U S t ∧ ¬coveredD U S t then (1:ℚ) else 0) := by
  apply umean_mono; intro t
  exact indicator (fun h => exception h.1 h.2)
#print axioms meanTransfer
#print axioms fullTransfer
#print axioms pairTransfer
#print axioms pathTransfer
#print axioms gapTransfer
end Aligned
