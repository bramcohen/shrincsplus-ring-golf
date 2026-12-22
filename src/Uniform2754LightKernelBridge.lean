import Uniform2754LightKernelWords
import Uniform2754LightRowsBridge
import Uniform2754LightKernelValid

/-! UNTESTED. Each packed word is certified once for every split of arrivals, independently of the starting count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightKernelWords

theorem readSlot_eq (M : _root_.Uniform2754.LightRows.Words) (u b : ℕ) (i j : Bool)
    (k e l s : ℕ) (h : Bool) (t : Fin 4)
    (word : M e l h t = rowWords7 u b i j e l h t) :
    readSlot M k e l s h t = slicedWord 5 u b k e l s i j h t := by
  rw [readSlot, word, slicedWord_light]
  unfold rowWords7
  by_cases narrow : e+l ≤ 5 <;> simp [narrow, natRead]

theorem KernelValid.of_words {u b q : ℕ} {p : Menu} {i j : Bool} {K : LaneTable}
    (M : _root_.Uniform2754.LightRows.Words)
    (words : ∀ n ≤ q, ∀ e ≤ n, ∀ h t, M e (n-e) h t = rowWords7 u b i j e (n-e) h t)
    (tiles : ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n,
      _root_.Uniform2754.LightKernelWords.check M p k n e (K k n e) = true) :
    KernelValid u b q p i j K := by
  intro k hk n hn e he
  have ok := tiles k hk n hn e he
  have read (s : ℕ) (h : Bool) (t : Fin 4) :=
    readSlot_eq M u b i j k e (n-e) s h t (words n (by omega) e he h t)
  simp only [_root_.Uniform2754.LightKernelWords.check, cell, read] at ok
  exact ok

#print axioms KernelValid.of_words
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
