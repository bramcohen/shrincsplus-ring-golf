import Uniform2752LargeFirstMoveCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)

/-- Average compatible orders after freely completing all draws.
Each term has its own mask, so the budget uses the evaluated mask once. -/
theorem fixed_pool {q : ℕ} {I : Type} (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (r : Ticket) (n : ℕ) (c : Change) (D : Finset I)
    (v : I → Fin q → Tape45 (Event.width k)) (labels : I → Fin 11 → Option (Fin q))
    (front : ℚ) (front0 : 0 ≤ front)
    (M : I → Fin 11 → Miss) (weight : I → ℚ) (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (counts : ∀ i ∈ D, tapeCounts (bundle45 k (v i)) (Event.path k r) t)
    (fits : ∀ i ∈ D, ∀ z, let C := Refresh.sameSite (bundle45 k (v i)) (Event.path k r) z;
      (∀ l, labels i z = some l → l ∈ freshSet C) ∧
      (labels i z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support)
    (budget : ∀ x, let N := p.historyMask k t (Event.path k r) c x
      p.shiftCost k q j t n (Event.path k r) c x = p.appliedCost k q j t n c N →
      (∑ i ∈ D with N = M i, weight i * (p.copies k t r (v i) c (labels i) x : ℚ)) ≤
        (Fintype.card (Moves t c) : ℚ) * front *
          ((∏ z, p.directionFee k j t c z (N z)) * p.shiftFactor k q t n)) :
    (∑ i ∈ D, weight i * ∑ u : Pool (Option (Fin q)) Ranks
        with tapeMask (bundle45 k (v i)) (Event.path k r) u = M i, (1 : ℚ)) ≤
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        (front * ∑ x, p.shiftCost k q j t n (Event.path k r) c x) := by
  letI : Nonempty (Moves t c) := ⟨(fun _ => (fun _ _ => false,fun _ _ => false,fun _ => false)),
    (fun _ => Equiv.refl _),(fun _ => (fun _ _ => false,fun _ => false))⟩
  let H := p.historyMask k t (Event.path k r) c
  let P := p.shiftCost k q j t n (Event.path k r) c
  let A := p.appliedCost k q j t n c
  let E := p.move k t (Event.path k r) c
  let F := fun i x => H x = M i ∧ P x = A (M i) ∧ p.compatible k t r (v i) c (labels i) x
  conv_rhs => arg 2; rw [mul_sum]
  refine counted_histories D (fun i u x => F i (E u x)) weight _ _ _ _ (by positivity)
    (rankVolume_pos t) weight0 ?_ ?_
  · intro i hi u
    refine le_trans (p.rank_fibre k j t r (v i) n c (labels i) (M i)
      (counts i hi) (fits i hi)) (le_of_eq ?_)
    refine congrArg (fun z : ℚ => (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) * z) ?_
    rw [sum_filter,sum_filter]
    refine Eq.trans (Equiv.sum_comp (E u) (fun x => if F i x then (1 : ℚ) else 0)).symm ?_
    refine sum_congr rfl fun x _ => ?_
    by_cases test : F i (E u x)
    · simp only [if_pos test]
    · simp only [if_neg test]
  · intro x
    simp only [F,H,P,E,p.move_mask,p.move_cost]
    by_cases accept : P x = A (H x)
    · have h := budget x accept
      rw [sum_filter,← p.applied_scale] at h
      refine le_trans ?_ (le_trans h (le_of_eq ?_))
      · refine sum_le_sum fun i hi => ?_
        by_cases eq : H x = M i
        · rw [if_pos eq]
          apply mul_le_mul_of_nonneg_left _ (weight0 i hi)
          have ok : P x = A (M i) := accept.trans (congrArg A eq)
          simp only [show p.historyMask k t (Event.path k r) c x = M i from eq,
            show p.shiftCost k q j t n (Event.path k r) c x = A (M i) from ok,true_and]
          exact Nat.cast_le.mpr (p.move_bound k t r (v i) c (labels i) (counts i hi)
            (fun z => ⟨(fits i hi z).1,(fits i hi z).2.1⟩) x)
        · have ne : p.historyMask k t (Event.path k r) c x ≠ M i := eq
          simp [ne]
      · unfold P A H at accept
        rw [accept]
        ring
    · have bad (i : I) : ¬ (p.historyMask k t (Event.path k r) c x = M i ∧
          p.shiftCost k q j t n (Event.path k r) c x = A (M i)) := by
        rintro ⟨hm,hp⟩
        exact accept (hp.trans (congrArg A hm.symm))
      have z (i : I) (u : Moves t c) : ¬ F i (E u x) := by
        simp only [F,E,H,P,p.move_mask,p.move_cost]
        exact fun h => bad i ⟨h.1,h.2.1⟩
      have price0 := p.shiftCost_nonneg k q j t n (Event.path k r) c x
      have lhs (i : I) : (univ.filter fun u => F i (E u x)) = ∅ :=
        filter_eq_empty_iff.mpr fun u _ => z i u
      simp only [F,E,H,P,p.move_mask,p.move_cost] at lhs
      simp only [lhs,card_empty,Nat.cast_zero,mul_zero,sum_const_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (rankVolume_pos t).le)
        (mul_nonneg front0 price0)

end Tariff
#print axioms Tariff.fixed_pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
