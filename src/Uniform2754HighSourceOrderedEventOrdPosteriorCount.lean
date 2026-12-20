import Uniform2754HighSourceOrderedEventOrdPremiumCell

/-! Use actual bucket counts. Zero denominators retain Lean's division convention. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def bucketCount {q : ℕ} (E : Bucket q → Prop) : ℕ := (univ.filter E).card

theorem bucket_mass {q : ℕ} (E : Bucket q → Prop) :
    probability E = (bucketCount E : ℚ) / Fintype.card (Bucket q) := by
  have eg (v : Bucket q) : Masks.ind (E v) = if E v then (1:ℚ) else 0 := by
    unfold Masks.ind
    by_cases h : E v <;> simp [h]
  simp only [probability, avg, eg, bucketCount]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem bucket_total_pos (q : ℕ) : (0 : ℚ) < Fintype.card (Bucket q) := by
  let : Nonempty (Bucket q) := ⟨default⟩
  exact_mod_cast Fintype.card_pos

variable {q : ℕ} {X : Type}
    (k : Fin 3) (x : Ticket) (D : BlockData q X)

def forecast (i : ℕ) (z w : X) : ℚ :=
  let H := history (D.hist i z)
  (bucketCount (advance k x D i z H w) : ℚ) / bucketCount H

theorem forecast_eq (i : ℕ) (z w : X) :
    forecast k x D i z w = kernelT k x D i z w := by
  unfold forecast kernelT transition
  rw [bucket_mass,bucket_mass,div_div_div_cancel_right₀ (bucket_total_pos q).ne']
  unfold advance passes
  simp only [and_assoc]

#print axioms forecast_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
