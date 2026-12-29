import Uniform2752InteriorBandScalarRow
import Uniform2752InteriorBandMixExchange

/-! A row certificate at the first date, assembled from the
individual changes and the front weights. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {X : Type} [Fintype X]

theorem mixture_row (den front c : ℕ) (V : QFlags) (Z : QChanges) (fi : FlagIn)
    (hc : c < fi.mix.length) (H : ℕ → ℚ) (w : Change → X → ℚ)
    (mark : X → Prop) (v e : X → ℚ) (nv : ∀ x, 0 ≤ v x) (ne : ∀ x, 0 ≤ e x)
    (H0 : ∀ d ∈ changes V Z fi, 0 ≤ H d.1)
    (w0 : ∀ d ∈ changes V Z fi, ∀ x, 0 ≤ w d x)
    (cap : ∀ d, H d ≤ (((fi.mix.getD c []).getD d 0 : ℕ) : ℚ) / front)
    (rows : ∀ d ∈ changes V Z fi, ∃ r : Row X X, r.Check (w d) mark v e
      ((qat d.2 c).1 / den) ((qat d.2 c).2 / den)) :
    ∃ r : Row X X, r.Check (mixture (changes V Z fi) H w) mark v e
      (qat (qflagStep den front V Z true fi).1 c).1
      (qat (qflagStep den front V Z true fi).1 c).2 := by
  apply scalar_row _ _ _ _ _ _ nv ne
  · apply mixture_bound den front c V Z fi false hc H w v nv H0 w0 cap
    intro d hd
    obtain ⟨r,h⟩ := rows d hd
    exact (r.local_bound (w0 d hd) h).1
  have nn (x : X) : 0 ≤ (if mark x then v x else e x) := by
    split
    · exact nv x
    exact ne x
  apply mixture_bound den front c V Z fi true hc H w _ nn H0 w0 cap
  intro d hd
  obtain ⟨r,h⟩ := rows d hd
  exact (r.local_bound (w0 d hd) h).2

#print axioms mixture_row
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
