import Uniform2754LightArrivalZero

/-! UNTESTED. The root rate is zero and both older counts vanish. Its packed mass is one regardless of the remaining count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu


def originDigit (n _e : ℕ) : ℕ := if n = 0 then 1 else 0

theorem origin_arrival (u q k n e : ℕ) (he : e ≤ n) :
    arrival u 0 q (Paired.Duty.start (Reuse.origin k)) n e = originDigit n e := by
  by_cases zero : n = 0
  · subst n
    have : e = 0 := by omega
    subst e
    exact arrival_zero u 0 q _
  have pos : 0 < e+(q+1)*(n-e) := by
    rw [Nat.succ_mul]
    omega
  have large : 1 < (2 : ℕ)^(e+(q+1)*(n-e)) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [hj, Nat.pow_succ]
    have : 0 < (2 : ℕ)^j := Nat.pow_pos (by decide)
    omega
  change JoinedAge.Gate.word (den u 0) 0 q k 0 0 0 0 0 (e+(q+1)*(n-e)) = _
  have mass (E L : ℕ) : JoinedAge.Gate.mass (den u 0) 0 q k 0 0 0 0 0 E L = 1 := by
    simp [JoinedAge.Gate.mass, JoinedAge.Gate.band]
  simp only [JoinedAge.Gate.word, JoinedAge.Gate.base, mass, originDigit, if_neg zero]
  rw [Nat.div_eq_of_lt large, Nat.zero_mod]

theorem origin_arrival_check (u q k : ℕ) :
    checkArrivalTable u 0 q (Paired.Duty.start (Reuse.origin k)) originDigit = true := by
  simp only [checkArrivalTable, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro n _ e he
  exact (origin_arrival u q k n e (by omega)).symm

#print axioms origin_arrival_check
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
