import Uniform2754OrderedGapSeedEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}



def growthNum (n u a : ℕ) (w : Paired.Window) :=
  4096*num u a*(n-w.k-w.x-w.y-w.z) +
    (w.y+7*Arrival.bit w.ty+2*w.z+6*Arrival.bit w.tz)*den u a

theorem growth_fraction (hu : Width u) (ha : a < 11) (n : ℕ) (w : Paired.Window) :
    stateRate n u a w = (growthNum n u a w : ℚ) / (128*den u a:ℕ) := by
  have d : 0 < (den u a:ℚ) := by exact_mod_cast (validUnit hu ha).1
  have bit (i : ℕ) : present i = (Arrival.bit i:ℚ) := by
    unfold present Arrival.bit
    split <;> simp
  simp only [stateRate,startRate,bit,growthNum,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  field_simp
  ring

theorem growth_limit (hu : Width u) (hn : n ≤ 73)
    (hw : recentCount w ≤ n) : growthNum n u a w ≤ 2*(128*den u a) := by
  have fast : 4096*num u a ≤ 2*den u a := by
    rcases hu with rfl|rfl|rfl <;> unfold num den <;> split_ifs <;> decide
  have e : 2*(n-w.k-w.x-w.y-w.z) + (w.y+7*Arrival.bit w.ty+2*w.z+6*Arrival.bit w.tz) ≤
      2*128 := by
    unfold recentCount at hw
    unfold Arrival.bit
    split_ifs <;> omega
  unfold growthNum
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ fast) le_rfl) ?_
  rw [mul_right_comm 2 (den u a),←add_mul,←mul_assoc 2 128]
  exact Nat.mul_le_mul_right _ e

#print axioms growth_fraction
#print axioms growth_limit

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
