import Uniform2754RimArithmetic
import Uniform2754HighSourceOrbitDualRim
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 1000

def openCells := ((Finset.range 6).product (Finset.range 35)).filter
  (fun z => 0 < z.2 ∧ 2 ≤ z.1+z.2 ∧ z.1+z.2 < 35)

theorem remaining_count : openCells.card = 188 := by decide +kernel

def MixedUpper : Prop :=
  ∀ c h : ℕ, (c,h) ∈ openCells →
    Pool.replay c h * (2^128 : ℤ) ≤ (get (lookup sparseReceipt c) h : ℤ) * denominator h

theorem smaller_cap (pay : MixedUpper) (c h : ℕ) (b : c < 6) (k : c+h < 35) :
    transfer c h ≤ limit sparseReceipt c h := by
  by_cases edge : h = 0 ∨ c+h ≤ 1
  · exact transfer_edge_le c h (by omega) edge
  have mem : (c,h) ∈ openCells := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr b,Finset.mem_range.mpr (show h < 35 by omega)⟩,?_⟩
    exact ⟨show 0 < h by omega,show 2 ≤ c+h by omega,k⟩
  have eq := pay c h mem
  rw [Pool.replay_eq] at eq
  unfold transfer limit
  rw [div_le_div_iff₀ (by exact_mod_cast denominator_pos h) (by positivity)]
  exact_mod_cast eq

theorem replay_implies_upper (run : MixedReplay) : MixedUpper := by
  intro c h mem
  simp only [openCells,Finset.mem_filter] at mem
  have z := transfer_le_of_replay run c h (by omega)
  unfold transfer limit at z
  rw [div_le_div_iff₀ (by exact_mod_cast denominator_pos h) (by positivity)] at z
  rw [Pool.replay_eq]
  exact_mod_cast z

#print axioms remaining_count
#print axioms smaller_cap
#print axioms replay_implies_upper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
