import Uniform2754HighSourceOrderedEventOrdPinSink
import Uniform2754HighSourceOrderedEventOrdPinPair
import Uniform2754HighSourceOrderedEventOrdPinTransport

/-! The root-child pair pays for itself. Reserve the rest of its column
for excesses of other families, allowing any larger auxiliary capacity. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.RunChain
open Finset PinFlow ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {R : ℕ → Finset Site} {b : ℕ → ℚ} {E : Field} {N : ℕ}

theorem pins_sink (hN : 11 ≤ N) (x : Site) :
    pinsOf 0 (sink N x) = {(11,x),(11,sh x)} := by
  ext p
  rw [pinsOf,mem_biUnion]
  constructor
  · rintro ⟨i,_,hi⟩
    by_cases h : i.val = 11
    · simpa [sink,h] using hi
    · simp [sink,h] at hi
  · intro hp
    exact ⟨⟨11,by omega⟩,mem_univ _,by simpa [sink] using hp⟩

theorem sink_pays (D : Schedule) (n : ℕ) (u : Site)
    (hR : ∀ a, R a = ∅ ∨ ∃ y, R a = {y})
    (he : ∀ a y, 0 ≤ E a y) (hb : ∀ a, 0 ≤ b a) (hN : 11 ≤ N)
    (hu : u ∉ kids (R 10)) (hz : sh u ∈ kids (R 10))
    (hd : sh u ∈ D.rootKid 11)
    (ho : ForestMass.orph R E 11 u ≤ D.orph 11 u)
    (hB : ((1 + b 11 : ℚ) : ℝ) ≤ D.B 11)
    (hw : E 10 (sh u) ≤ D.w 11) :
    ForestJoint.joint R b (pinsOf 0 (sink N u)) E N ≤
      D.mass (readDay (sink N u)) (n+2) 9 ∅ := by
  rw [pins_sink hN,mass_sink D hN]
  apply (pair_le hR he hb (show 10 < N by omega) hu hz).trans
  let a := siteAct 1 (D.B 11) (D.orph 11) (D.rootKid 11) ∅
  have ha : 0 ≤ a u := siteAct_nonneg zero_le_one (D.hB 11) (D.horph 11) _ _ _
  have ha1 : 1 ≤ a (sh u) := by
    have hn := mul_nonneg (D.horph 11 (sh u)) (D.hB 11)
    simp only [a,siteAct,mul_one,if_pos hd]
    split <;> linarith
  have ha2 : ForestMass.orph R E 11 u * ((1 + b 11 : ℚ) : ℝ) ≤ a u := by
    have hb' : (0:ℝ) ≤ ((1 + b 11 : ℚ) : ℝ) := by exact_mod_cast add_nonneg zero_le_one (hb 11)
    apply (mul_le_mul ho hB hb' (D.horph _ _)).trans
    simp only [a,siteAct,mul_one]
    split_ifs <;> linarith
  rw [mul_comm _ (E 10 (sh u))]
  exact mul_le_mul hw (ha2.trans (le_mul_of_one_le_right ha ha1))
    (mul_nonneg (orph_nonneg (roots := R) he 11 u)
      (by exact_mod_cast add_nonneg zero_le_one (hb 11))) (D.hw 11)

#print axioms sink_pays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.RunChain
