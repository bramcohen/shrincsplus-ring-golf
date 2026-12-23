import Uniform2754LightMatrixStripe
import Uniform2754LightInvoiceBank

/-! UNTESTED. Each count has three first-block checks and one shared check for the other six blocks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open Paired.RapidRank
open _root_.Uniform2754.LightMatrixBank

theorem invoice_of_stripes (width : Fin 3 → ℕ) (first : Fin 3 → Bank) (rest : Bank) (q : ℕ)
    (one : ∀ i, ∀ n ≤ q, stripe (first i) (widthAt (kindAt (width i) 1)) 1 n = true)
    (shared : ∀ n ≤ q, stripe rest 16 2 n = true)
    (i : Fin 3) (b k : ℕ) (lo : 1 ≤ b) (hi : b ≤ 7) (size : k ≤ q) :
    MatrixValid (width i) b k (invoiceBank first rest i b) := by
  refine MatrixValid.invoice width (q := q) ?_ ?_ i b k lo hi size
  · intro j n hn e he
    have block : blockAt (kindAt (width j) 1) = 1 := by
      unfold kindAt blockAt
      split_ifs <;> first | rfl | simp_all | omega
    rw [block]
    exact stripe_sound (one j n hn) e he
  · intro n hn e he
    exact stripe_sound (shared n hn) e he

#print axioms invoice_of_stripes
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
