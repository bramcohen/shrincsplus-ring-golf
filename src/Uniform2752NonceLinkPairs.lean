import Uniform2752NonceLinkReadout

/-! NonceLinkReadout2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf Finset
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000
namespace LinkReadout
variable {N : ℕ}

variable {L : Tp N → Prop} (p : Path L)

theorem Path.pair_bound (v u : Fin N) (lt : v < u) :
    (∑ d : Tp N, ind (p.pairEvent v u d)) ≤
      floorQ ^ 2 * (h2_2752 + 3*h3_2752) * (Fintype.card (Tp N) : ℚ) := by
  let f := fun t : Words N => ind (p.two v u t ∨ ∃ j, p.three v u j t)
  change (∑ d, f (words N d)) ≤ _
  rw [Equiv.sum_comp (words N) f, Fintype.card_congr (words N)]
  have dbl := paired (rate := h2_2752) (event := p.two v u)
    (by decide +kernel) (p.double v u lt)
  have tri (j : Fin 3) := paired (rate := h3_2752) (event := p.three v u j)
    (by decide +kernel) (p.triple v u lt j)
  calc
    _ ≤ ∑ t : Words N, (ind (p.two v u t) + ∑ j, ind (p.three v u j t)) :=
      sum_le_sum fun t _ => union_ind (p.two v u t) (fun j => p.three v u j t)
    _ = (∑ t, ind (p.two v u t)) + ∑ j, ∑ t, ind (p.three v u j t) := by
      rw [sum_add_distrib]
      exact congrArg ((∑ t, ind (p.two v u t)) + ·) sum_comm
    _ ≤ (Fintype.card (Words N) : ℚ) * (floorQ^2*h2_2752) +
        ∑ _j : Fin 3, (Fintype.card (Words N) : ℚ) * (floorQ^2*h3_2752) :=
      add_le_add dbl (sum_le_sum fun j _ => tri j)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

#print axioms Path.pair_bound
end LinkReadout
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
