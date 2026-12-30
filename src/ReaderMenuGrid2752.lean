import ReaderPartialProbe2752
import ReaderPath2752

/-! The eM input to gridBounds_of_gates_pop from a mixture of partial
probes. The source marginal supplies cover and charge. PhysicalMenu2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu Uniform2754.Menu.Transport Uniform2754.Menu.Transport.Probe
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 550
set_option maxRecDepth 7000

theorem partial_eM {Ω A S C : Type} [Fintype Ω] [Fintype A] [Fintype S] [Fintype C]
    (M Z : Ω → A → S → ℚ) (D : C → Type) [∀ c, Fintype (D c)] [∀ c, DecidableEq (D c)]
    (E : ∀ c, D c → Finset Label)
    (r : ∀ c, (D c → Label) → Option (D c × Label))
    (scale : C → ℚ) (nonneg : ∀ c, 0 ≤ scale c)
    (small : ∀ c j, (E c j).card ≤ 24)
    (stable : ∀ c, StableAt (E c) (r c))
    (cover : (∑ ω, ∑ a, ∑ s, M ω a s) ≤
      ∑ c, scale c * ∑ x ∈ (box (E c)).filter (wins (r c)), weight (E c) x)
    (charge : (∑ c, scale c * ∑ y ∈ (box (E c)).filter (fun y => r c y ≠ none),
      weight (E c) y) ≤ ∑ ω, ∑ a, ∑ s, Z ω a s) :
    (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s := by
  have hc : 0 ≤ Probe.ceiling :=
    div_nonneg exact_limits.1 (sub_pos.mpr exact_limits.2.1).le
  rw [show readerGamma = Probe.ceiling from rfl, mul_comm Probe.ceiling]
  refine cover.trans (le_trans ?_ (mul_le_mul_of_nonneg_right charge hc))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (partial_average (E c) (r c) (small c) (stable c)) (nonneg c)

#print axioms partial_eM
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
