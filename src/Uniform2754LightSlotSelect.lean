import Uniform2754LightSourceChecks

/-! UNTESTED. A nonsaturated hit selects one word. At saturation
all four tags feed hit zero, even if the capacity itself is zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paired Reuse Paths
noncomputable section
set_option maxHeartbeats 1800000

def selectHit (c s g d : ℕ) (j : Bool) (f : Fin 4 → ℕ) :=
  if slotGroupIndex s j = g then
    if s = c then
      if d = 0 then f 0 + f 1 + f 2 + f 3 else 0
    else if hd : d < 4 then f ⟨d,hd⟩ else 0
  else 0

theorem selectHit_eq (c s g d : ℕ) (j : Bool) (f : Fin 4 → ℕ) :
    selectHit c s g d j f =
      ∑ t : Fin 4, if slotGroupIndex s j = g ∧ slotHitIndex c s t = d then f t else 0 := by
  by_cases hg : slotGroupIndex s j = g
  · rw [selectHit, if_pos hg]
    simp only [and_iff_right hg]
    by_cases hs : s = c
    · subst s
      by_cases hd : d = 0
      · subst d
        simp [slotHitIndex, lightFinFour]
      · simp [slotHitIndex, hd, Ne.symm hd]
    · rw [if_neg hs]
      simp only [slotHitIndex, if_neg hs]
      by_cases hd : d < 4
      · rw [dif_pos hd, sum_eq_single_of_mem (⟨d,hd⟩ : Fin 4) (mem_univ _)]
        · rw [if_pos rfl]
        · intro t _ ht
          exact if_neg (fun he => ht (Fin.ext he))
      · rw [dif_neg hd]
        symm
        exact sum_eq_zero fun t _ => if_neg (by omega)
  · simp [selectHit, hg]

def selectedPart (c : ℕ) (f : ℕ → Bool → Fin 4 → ℕ) (g d : ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun s =>
    selectHit c s g d false (f s false) + selectHit c s g d true (f s true)) (c+1)

theorem selectedPart_eq (c : ℕ) (f : ℕ → Bool → Fin 4 → ℕ) (g d : ℕ) :
    selectedPart c f g d = slotPart c f g d := by
  simp only [selectedPart, lightSumTo_eq, slotPart, lightBoolSum, selectHit_eq]

def selectedLiteral (u b q k n e : ℕ) (h : Bool) (next : Menu) (g d : ℕ) :=
  selectedPart (k+n) (slotTerm u b k n e h next g) g d *
    (2^24)^(q-(k+n)) * 4096^(q-n) * (16*radix b)^(q-(k+n))

theorem selectedLiteral_eq (u b q k n e : ℕ) (h : Bool) (next : Menu) (g d : ℕ) :
    selectedLiteral u b q k n e h next g d = slotLiteral u b q k n e h next g d := by
  rw [selectedLiteral, selectedPart_eq, slotLiteral]

def selectedRow (u b q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ)
    (k : ℕ) (h : Bool) (g d : ℕ) : Bool :=
  (List.range (min 8 (q-k) + 1)).all fun n =>
    (List.range (n+1)).all fun e =>
      decide (selectedLiteral u b q k n e h next g d ≤
        digit (((2*k+h.toNat)*6+g)*4+d) (n*(n+1)/2+e))

theorem selectedRow_eq (u b q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ)
    (k : ℕ) (h : Bool) (g d : ℕ) :
    selectedRow u b q next digit k h g d = matrixRowCheck u b q next digit k h g d := by
  simp only [selectedRow, matrixRowCheck, selectedLiteral_eq]

#print axioms selectedRow_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
