import Uniform2754HighSourceOrbitRankAveraged
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace Digits
open Rolling
variable {X U : Type} [Fintype X] [Fintype U]
    (u : U → ℚ) (T : U → Digits X) (w : Rolling.Block) (p z : Census)
    (M : WordMask) (clean endBlock : Bool) (j r s : ℕ)

def remainder :=
  (1/3:ℚ)^s * w.marker * (1/(if endBlock then 256 else 512))^(j+(r+s)-w.returns)

theorem rankEdge
    (legal : Rolling.admissible w p j (r+s) ∧ Rolling.changed endBlock w p j (r+s)=z)
    (valid : w.valid)
    (price : meanMode u T w.k w.fresh w.survivors M clean ≤ w.rank)
    (f : U → Outcomes X w.k w.fresh → ℚ)
    (localPrice : ∀ i b, f i b ≤
      u i*(T i).share w.survivors M clean b * remainder w endBlock j r s) :
    (∑ i,∑ b,f i b) / w.fresh.factorial ≤ channel endBlock w p z j r s := by
  have nz : 0 ≤ remainder w endBlock j r s := by
    have x := valid.2.2.2.2
    unfold remainder
    split <;> positivity
  have e := mul_le_mul_of_nonneg_right price nz
  rw [meanEq,div_mul_eq_mul_div,sum_mul] at e
  simp_rw [sum_mul] at e
  rw [channel,if_pos legal]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => sum_le_sum fun b _ => localPrice i b) (by positivity)
    _ ≤ _ := e
    _ = _ := by unfold remainder; ring
#print axioms rankEdge
end Digits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
