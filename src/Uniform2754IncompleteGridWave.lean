import Uniform2754IncompleteGridValue
import Uniform2754IncompleteWaveRound
import Uniform2754IncompleteGridAll
namespace Uniform2754.GridCalc
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open IncompleteRows (Roots lowerNode upperNode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

open Terminal EarlyCut

theorem grid_one (n : ℕ) (hn : 0 < n) : grid.up n 1 = 1 := by
  have eq : (Terminal.tier n 1 : ℚ≥0) / Terminal.tier n 1 = 1 :=
    div_self (by exact_mod_cast (tierPos n 1).ne')
  have up := IncompleteRows.RootGrid.upper _ (tierPos n 1)
    (i:=tier n 1) (x:=1) hn (by rw [eq,one_pow])
  rw [eq] at up
  apply le_antisymm up
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [one_pow]
  exact grid.sound n 1 hn

theorem wave_eq (r d j : ℕ) (hr : 0 < r) (ok : wave r d j = true) :
    Curve r (EarlyCut.factor grid r d j) := by
  simp only [wave,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨p,l⟩,u⟩,h⟩ := ok
  have ep := root_eq r 1 (2^(d*(r-1))) hr (by positivity) p
  have el := root_eq 8 1 (2^(d*j*low r)) (by decide) (by positivity) l
  have eu := root_eq 8 1 (2^(d*j*high r)) (by decide) (by positivity) u
  simp only [Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at ep el eu
  have ll : lowerNode r ≠ 0 := by unfold lowerNode; split_ifs <;> decide
  have hh : upperNode r ≠ 0 := by unfold upperNode; split_ifs <;> decide
  simp only [Curve,if_neg hr.ne',EarlyCut.factor,if_neg ll,if_neg hh,
    div_pow,one_pow]
  rw [pow_mul (2:ℚ≥0) d (r-1)] at ep
  change _ ≤ grid.up 8 (1 / 2 ^ (d*j*low r)) ^ _ * grid.up 8 (1 / 2 ^ (d*j*high r)) ^ _
  rw [ep,el,eu,←amount_pow (root r 1 (2^(d*(r-1)))) j]
  apply amount_chord r _ _ _ h
  · exact pow_pos (root_pos _ _ _) _
  · exact root_pos _ _ _
  · exact root_pos _ _ _

theorem waveChecks : EarlyCut.Checks grid where
  unit r lo _ := grid_one r (by omega)
  chord r lo hi d hd top j hj cap :=
    wave_eq r d j (by omega) (allWave lo hi hd top hj cap)

#print axioms waveChecks
end
end Uniform2754.GridCalc
