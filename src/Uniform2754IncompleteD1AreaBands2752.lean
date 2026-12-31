import Uniform2754IncompleteTerminalRound
import Uniform2754IncompleteMarkerSplit

/-! Five shared positive-count label rows for the area lanes.
See docs/reduction/D1AreaBands2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace AreaBands2752

def row2 : List ℕ := [0, 4096, 7095, 10837, 15864, 22806, 32511]
def row3 : List ℕ := [0, 4096, 8521, 14989, 24913, 40421, 64852]
def row4 : List ℕ := [0, 4096, 9337, 17628, 31220, 53813, 91594]
def row7 : List ℕ := [0, 4096, 10504, 21714, 41730, 77745, 142775]

def den (r : ℕ) := if r ≤ 7 then 4096 else (1 : ℕ)

def word (r i : ℕ) : ℕ :=
  if r ≤ 7 then
    (if r = 2 then row2 else if r = 3 then row3 else if r = 4 then row4 else row7).getD i 0
  else 2^i - 1

theorem powers : ∀ r : Fin 29, 2 ≤ r.val → ∀ i : Fin 7,
    (2^i.val - 1 : ℕ)^(r.val-1) * den r.val ^ r.val ≤ word r.val i.val ^ r.val := by
  decide +kernel

theorem divides (r : ℕ) (x : ℚ≥0) : den r ∣ Terminal.tier r x := by
  by_cases h : r ≤ 7
  · simp only [den, if_pos h, Terminal.tier, if_neg (show r ≠ 8 by omega)]
    decide
  · simp [den,h]

theorem point (r : ℕ) (x : ℚ≥0) (w : ℕ) (hr : 0 < r)
    (bound : x * (den r : ℚ≥0)^r ≤ (w : ℚ≥0)^r) :
    Terminal.grid.up r x ≤ (w : ℚ≥0) / den r := by
  have hd : 0 < (den r : ℚ≥0) := by
    exact_mod_cast (show 0 < den r by unfold den; split <;> decide)
  have hs : 0 < (Terminal.tier r x : ℚ≥0) := by exact_mod_cast Terminal.tierPos r x
  obtain ⟨k,hk⟩ := divides r x
  have eq : ((w*k : ℕ) : ℚ≥0) / Terminal.tier r x = (w : ℚ≥0) / den r := by
    rw [div_eq_div_iff hs.ne' hd.ne', hk]
    push_cast
    ring
  rw [← eq]
  apply RootGrid.upper _ (Terminal.tierPos r x) hr
  rw [eq, div_pow, le_div_iff₀ (pow_pos hd r)]
  exact bound

theorem label_le {r i : ℕ} (hr : 2 ≤ r) (top : r ≤ 28) (hi : i < 7) :
    labelPrice Terminal.grid r i ≤ (word r i : ℚ) / den r := by
  have base : labelBase i = ((2^i - 1 : ℕ) : ℚ≥0) := by
    apply Subtype.ext
    change (2:ℚ)^i - 1 = ((2^i - 1 : ℕ) : ℚ)
    rw [Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))]
    norm_cast
  have pow : (2^i - 1 : ℕ)^(r-1) * den r ^ r ≤ word r i ^ r :=
    powers ⟨r, by omega⟩ hr ⟨i,hi⟩
  have b := point r (labelBase i^(r-1)) (word r i) (by omega) (by
    rw [base]
    exact_mod_cast pow)
  unfold labelPrice
  exact_mod_cast b

theorem label_zero (i : ℕ) : labelPrice Terminal.grid 0 i = 0 := by
  simp [labelPrice, Terminal.grid, RootGrid.roots]

end AreaBands2752
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
