import Uniform2754HighSourceOrderedEventOrdLinkStep
import Uniform2754HighSourceOrderedEventOrdLinkEnd

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Finite numerical obligations for a block. Only columns 0 through
16 and attainable entry counts need to be tested. -/
structure PriceOK (k : Fin 3) (b : Fin 11) (n : ℕ) (R : Rule)
    (v w : ℕ → ℚ) : Prop where
  valid : (R.plan w).Valid n
  rows : ∀ c ≤ 16, c ≤ n → (R.plan w).price k b n c ≤ v c

variable (k : Fin 3) (b : Fin 11) {n : ℕ}

theorem price_clip (P : Plan) (c : ℕ) :
    P.price k b n c = P.price k b n (min 16 c) := by
  by_cases h : 16 ≤ c
  · rw [min_eq_left h]
    simp only [Plan.price,h,ite_true,le_refl]
  rw [min_eq_right (by omega : c ≤ 16)]

theorem checked_step (A : Population n → ℚ) (R : Rule) (v w : ℕ → ℚ)
    (ha : knownAt k b A) (hn : ∀ z, 0 ≤ A z) (hc : PriceOK k b n R v w) :
    avg (fun z => A z * (charge k b z R * w (clipped k (4*(b.val+1)) z))) ≤
      avg (fun z => A z * v (clipped k (4*b.val) z)) := by
  have h := block_step k b A (fun _ => R.plan w) ha hn (fun _ _ _ => rfl) (fun _ => hc.valid)
  simp only [exit_pay] at h
  apply h.trans
  apply avgMono
  intro z
  apply mul_le_mul_of_nonneg_left _ (hn z)
  rw [price_clip]
  exact hc.rows _ (min_le_left _ _) ((min_le_right _ _).trans (count_le k _ z))

#print axioms checked_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
