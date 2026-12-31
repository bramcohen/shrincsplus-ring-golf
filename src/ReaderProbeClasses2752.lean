import ReaderProbeFlow2752
import ReaderPath2752

/-! See ProbeClasses2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu Uniform2754.Menu.Transport Uniform2754.Menu.Transport.Probe
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 550
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

theorem flow_eM {Ω A S C : Type} [Fintype Ω] [Fintype A] [Fintype S] [Fintype C]
    (M Z : Ω → A → S → ℚ) (D Y : C → Type)
    [∀ c, Fintype (D c)] [∀ c, DecidableEq (D c)] [∀ c, Fintype (Y c)]
    (E : ∀ c, D c → Finset Label)
    (K : ∀ c, (D c → Label) → Y c → ℚ)
    (r : ∀ c, (D c → Label) → Y c → Option (D c × Label))
    (scale : C → ℚ) (nonneg : ∀ c, 0 ≤ scale c)
    (small : ∀ c j, (E c j).card ≤ 24)
    (pos : ∀ c x, x ∈ box (E c) → ∀ i, 0 ≤ K c x i)
    (flow : ∀ c x, x ∈ box (E c) → ∀ j u, u ∈ allowed (E c) j →
      let y := Function.update x j u
      CanMove (K c x) (K c y) (requests (r c x) j (x j)) (requests (r c y) j (x j)))
    (cover : (∑ ω, ∑ a, ∑ s, M ω a s) ≤
      ∑ c, scale c * ∑ x ∈ box (E c), weight (E c) x *
        ∑ i, winningMass x (K c x i) (r c x i))
    (charge : (∑ c, scale c * ∑ x ∈ box (E c), weight (E c) x *
        ∑ i, if (r c x i).isSome then K c x i else 0) ≤ ∑ ω, ∑ a, ∑ s, Z ω a s) :
    (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s := by
  have hc : 0 ≤ Probe.ceiling :=
    div_nonneg exact_limits.1 (sub_pos.mpr exact_limits.2.1).le
  rw [show readerGamma = Probe.ceiling from rfl, mul_comm Probe.ceiling]
  refine cover.trans (le_trans ?_ (mul_le_mul_of_nonneg_right charge hc))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (flow_average (E c) (small c) (K c) (r c) (pos c) (flow c)) (nonneg c)

#print axioms flow_eM
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
