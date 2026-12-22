import Uniform2754LightKernelBridge

/-! UNTESTED. The kernel certificate depends on `(u, b, i, j)` only through the packed words
`rowWords7 u b i j`: when two such word tables agree, `slicedWord` agrees (`slicedWord_of_words`), so
the tiles agree (`kernelTile_of_words`) and `KernelValid.of_words_eq` transfers the certificate. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightKernelWords

theorem slicedWord_of_words {u b u' b' : ℕ} {i j i' j' : Bool}
    (same : ∀ e l h t, rowWords7 u b i j e l h t = rowWords7 u' b' i' j' e l h t)
    (k e l s : ℕ) (h : Bool) (t : Fin 4) :
    slicedWord 5 u b k e l s i j h t = slicedWord 5 u' b' k e l s i' j' h t := by
  have hM : rowWords7 u b i j = rowWords7 u' b' i' j' :=
    funext fun e => funext fun l => funext fun h => funext fun t => same e l h t
  rw [← readSlot_eq (rowWords7 u b i j) u b i j k e l s h t rfl, hM]
  exact readSlot_eq (rowWords7 u' b' i' j') u' b' i' j' k e l s h t rfl

theorem kernelTile_of_words {u b u' b' : ℕ} {i j i' j' : Bool} (p : Menu) (K : LaneTable)
    (same : ∀ e l h t, rowWords7 u b i j e l h t = rowWords7 u' b' i' j' e l h t) (k n e : ℕ) :
    kernelTile u b p i j K k n e = kernelTile u' b' p i' j' K k n e := by
  simp only [kernelTile, slicedWord_of_words same]

theorem KernelValid.of_words_eq {u b u' b' q : ℕ} {p : Menu} {i j i' j' : Bool} {K : LaneTable}
    (ok : KernelValid u b q p i j K)
    (same : ∀ e l h t, rowWords7 u b i j e l h t = rowWords7 u' b' i' j' e l h t) :
    KernelValid u' b' q p i' j' K := by
  intro k hk n hn e he
  have := ok k hk n hn e he
  rwa [kernelTile_of_words p K same] at this

#print axioms slicedWord_of_words
#print axioms KernelValid.of_words_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
