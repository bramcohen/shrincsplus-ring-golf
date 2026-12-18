import Alias29InitialScore
import Alias29GridPiece
import Alias29IntegerLane
import Alias29EntrySize
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000
set_option exponentiation.threshold 70000
def rowDelta (b s k a c i : ℕ) := Integer.row (Integer.shape b) s 2 k a c i -
    Integer.row (Integer.shape b) s 0 k a c i
theorem binsRead (b s m k a c i : ℕ) :
    Integer.row (Integer.shape b) s m k a c i =
      Convolve.reversed Integer.B (bins b s m k a c i) := by
  exact Integer.reverseRow (fun j => Integer.field (Integer.grid (Integer.shape b) s m k a c) (i*12+j))
theorem binsGain (b s k a c i : ℕ)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (hk : k≠0) (ht : k+a+c≤6) (hi : i≤k+a+c) :
    rowDelta b s k a c i = Convolve.reversed Integer.B (gain b s k a c i) := by
  rw [rowDelta,binsRead,binsRead]
  suffices h : Convolve.reversed Integer.B (bins b s 2 k a c i) =
      Convolve.reversed Integer.B (gain b s k a c i) +
      Convolve.reversed Integer.B (bins b s 0 k a c i) by rw [h,Nat.add_sub_cancel]
  rw [Convolve.reversed,Convolve.reversed,Convolve.reversed,pack,pack,pack,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [←add_mul,gain,Nat.sub_add_cancel (binsOrder _ _ _ _ _ _ j hs hb hk ht hi).1]
theorem gainSmall (b s k a c i : ℕ) : ∑ j, gain b s k a c i j < Integer.B := by
  have h (j : Fin 12) : gain b s k a c i j ≤ 2^136 := by
    unfold gain bins Integer.field
    exact (Nat.sub_le ..).trans (Nat.mod_lt _ (by decide : FastRows.base>0)).le
  refine (sum_le_sum (fun j _ => h j)).trans_lt ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  decide +kernel
theorem readReversed (v : Convolve.Kernel) (h : ∑ j, v j < Integer.B) :
    Integer.summ (fun r => (Convolve.reversed Integer.B v >>> (Integer.W*r))%Integer.B) 12 =
    ∑ j, v j := by
  rw [Integer.summed]
  simp_rw [Integer.atShift,Convolve.reversed]
  have e (i : ℕ) (hi : i ∈ range 12) :=
    recover Integer.B v Convolve.flipAt 12 (fun j => by unfold Convolve.flipAt;omega) h i (mem_range.mp hi)
  rw [sum_congr rfl e]
  have all : ∀ j ∈ univ, Convolve.flipAt j ∈ range 12 := by intro j _;rw [mem_range];unfold Convolve.flipAt;omega
  exact sum_fiberwise_of_maps_to all v
theorem gainMass (b s k a c i : ℕ)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (hk : k≠0) (ht : k+a+c≤6) (hi : i≤k+a+c) :
    Integer.mass (Integer.shape b) s k a c i =
      (∑ j, bins b s 0 k a c i j) + ∑ j, gain b s k a c i j := by
  rw [binsMass,←sum_add_distrib]
  exact sum_congr rfl fun j _ => (Nat.add_sub_of_le (binsOrder _ _ _ _ _ _ j hs hb hk ht hi).1).symm
#print axioms readReversed
#print axioms binsGain
end
end Short2755.Primary.RootGame.Alias29.Reentry
