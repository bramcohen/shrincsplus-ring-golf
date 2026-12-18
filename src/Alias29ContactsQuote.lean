import Alias29ContactsPacked
import Alias29Guard

namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Moment Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {H : Type} [Fintype H] [DecidableEq H]
abbrev Sample (H : Type) := H → Site × Column

def suffixLaw {x : Site} {w : H → Site → ℚ} {a p : H → ℚ}
    (b : ∀ h, Bounds x (w h) (a h) (p h)) : Law (Sample H) where
  wt t := ∏ h, draws w h (t h)
  pos t := prod_nonneg (fun h _ => div_nonneg ((b h).pos (t h).1) (Nat.cast_nonneg _))
  unit := by
    rw [←Fintype.prod_sum (draws w)]
    exact prod_eq_one (fun h _ => (drawSum (w h)).trans (b h).total)

def fraction (x : Site) (t : Sample H) :=
  Masks.pass uniform (realize x) (fun h => decode h (t h))

omit [Fintype H] [DecidableEq H] in
theorem fractionPos (x : Site) (t : Sample H) : 0 ≤ fraction x t := by
  unfold fraction Masks.pass
  apply sum_nonneg
  intro i _
  apply mul_nonneg (by norm_num [uniform])
  unfold Masks.ind
  split <;> norm_num

theorem suffixMoment {x : Site} {w : H → Site → ℚ} {a p : H → ℚ}
    (b : ∀ h, Bounds x (w h) (a h) (p h)) (d : ℕ) :
    (suffixLaw b).ev (fun i => (fraction x i)^d) = moment x w d := rfl

theorem suffixQuote {x : Site} {w : H → Site → ℚ} {a p : H → ℚ}
    (b : ∀ h, Bounds x (w h) (a h) (p h)) (z y M D : ℚ)
    (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hm : packedOne a p ≤ M) (hd : packedPair a p * z / (4*width) ≤ D) :
    (∀ i : Sample H, 0 ≤ keep M D y * fraction x i ∧ keep M D y * fraction x i ≤ y * fraction x i) ∧
    (suffixLaw b).ev (guardCost (fraction x) z y (keep M D y)) ≤ quote M D y := by
  obtain ⟨first,second⟩ := physicalPacked x w a p b
  apply guardChoice (suffixLaw b) (fraction x) z y M D (fractionPos x) hz hy
  · rw [←suffixMoment b] at first
    simp only [pow_one] at first
    exact first.trans hm
  · rw [suffixMoment]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right second hz)
      (by decide +kernel : 0 ≤ 4*width)).trans hd

#print axioms suffixQuote
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
