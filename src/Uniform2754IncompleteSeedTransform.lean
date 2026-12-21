import Uniform2754IncompleteSeedGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def endSum (d i l : ℕ) : ℚ :=
  ∑ b ∈ range (l+1), (l.choose b : ℚ) * polyPrice (l-b) d * guardSum i b

theorem transform_end (M : Finset (Fin 8)) (i l : ℕ) :
    ∑ A ∈ M.powerset, terminalPrice8 A.card i l = endSum M.card i l := by
  unfold terminalPrice8 endSum guardSum
  simp_rw [sum_comm (s:=range (i+1)) (t:=range (l+1))]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro a ha
  by_cases small : a+b ≤ 4
  · simp only [grade8,if_pos small,←mul_sum,←sum_mul,transform8]
    ring
  simp [grade8,small]

#print axioms transform_end
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
