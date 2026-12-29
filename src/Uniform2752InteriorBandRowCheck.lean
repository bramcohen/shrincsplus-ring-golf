import Uniform2752InteriorBandAdvSum

/-! A row with physical witnesses has both its continuations bounded
by the corresponding components of the exact rational advance. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {X : Type} [Fintype X]

def readSide (L R : QVec) (h : ℕ) (b : Bool) := qat (if b then R else L) h

def physicalRow (den : ℕ) (H : Finset ℕ) (L R : QVec) (es : List Entry)
    (next : X → H) (side : X → Bool) (scale : X → ℚ)
    (nn : ∀ h ∈ H, ∀ b, 0 ≤ (readSide L R h b).1 ∧ 0 ≤ (readSide L R h b).2) :
    Row X H where
  row := next
  side := side
  scale := scale
  V h b := (readSide L R h.val b).1
  E h b := (readSide L R h.val b).2
  allow h m := fees den h.val m es
  V0 h b := (nn _ h.property b).1
  E0 h b := (nn _ h.property b).2

theorem row_check (den : ℕ) (H : Finset ℕ) (L R : QVec) (es : List Entry)
    (rows : ∀ e ∈ es, e.h ∈ H)
    (next : X → H) (side : X → Bool) (scale : X → ℚ)
    (nn : ∀ h ∈ H, ∀ b, 0 ≤ (readSide L R h b).1 ∧ 0 ≤ (readSide L R h b).2)
    (w : X → ℚ) (m : X → Prop) (v e : X → ℚ)
    (fit : ∀ j : H, ∀ b, Fits
      (((physicalRow den H L R es next side scale nn).step w m).pair j b)
      (fees den j.val b es))
    (full : ∀ x, w x ≠ 0 → v x ≤ scale x * (readSide L R (next x).val (side x)).1)
    (marked : ∀ x, w x ≠ 0 → e x ≤ scale x * (readSide L R (next x).val (side x)).2) :
    (physicalRow den H L R es next side scale nn).Check w m v e
      ((qadvRow L R es).1 / den) ((qadvRow L R es).2 / den) := by
  have eq (b : Bool) : ∑ j : H, output den b L R es j.val =
      component b (qadvRow L R es) / den := by
    rw [← adv_sum den b L R es H rows]
    exact sum_attach H _
  exact ⟨fit,full,marked,le_of_eq (eq false),le_of_eq (eq true)⟩

#print axioms row_check
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
