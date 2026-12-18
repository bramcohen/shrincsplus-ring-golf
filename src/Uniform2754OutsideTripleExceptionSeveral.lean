import Uniform2754OutsideTripleExceptionBind
import Uniform2754OutsideTripleExceptionGroup
import Uniform2754OutsideTripleLoadBandBlocked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Up to four simultaneous prescribed helper tickets. Each ticket may
spoil a block of adjacent probes, irrespective of its conditional law. -/
theorem manyOffers (F : Finset (Fin n)) (nn : ∀ a, 0 ≤ W a) (price : OtherRates k t r W F)
    (lo : 2 ≤ F.card) (hi : F.card ≤ 4) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r ∧ allOffered k t r F a) ≤
      F.card/64 * mass W (allOffered k t r F) := by
  apply aggregateOffers nn price
  intro v U used pos pin rates
  have apart : Apart k t r v F := by
    intro i hi b z hb hz le hit
    exact blockedLate (x:=v i) (usedAlias _ _ (used i hi)) hb hz le hit
  have pay := omitContinue certified pos apart (fun ok => otherRow pos rates ok)
    0 0 .start le_rfl F (by exact Subset.rfl) hi
  have fee : (certified.fee F.card 0 0:ℚ) ≤ (scale:ℚ) * (F.card/64) := by
    have cap : (64:ℚ) * certified.fee F.card 0 0 ≤ F.card * (scale:ℚ) := by
      exact_mod_cast certified.initial F.card lo hi
    linarith only [cap]
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ) < scale)
  rw [←mul_assoc,←emptyHistory k t r U]
  refine le_trans ?_ (pay.trans (mul_le_mul_of_nonneg_right fee
    (sum_nonneg (fun _ _ => ite_nonneg (pos _) le_rfl))))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i event
    by_cases weight : U a = 0
    · simp [weight]
    have yes : omitPending v F F k t r univ [] 0 0 a := by
      refine ⟨by simp [realizes],?_⟩
      intro b _ hb clear
      obtain ⟨e,he,hit,i,here⟩ := denseCover event ht hn hb
      refine ⟨e,he,hit,Or.inl rfl,i,mem_sdiff.mpr ⟨mem_univ _,?_⟩,here⟩
      intro paid
      have eq : a i = v i := by by_contra ne; exact weight (pin i paid a ne)
      rw [eq] at here
      exact clear i paid ⟨e,he,hit,here⟩
    rw [if_pos yes]
  exact ite_nonneg (pos a) le_rfl

#print axioms manyOffers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
