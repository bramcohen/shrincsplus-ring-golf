import Uniform2754IncompleteSideBatchCost
namespace Uniform2754.SideEval.Wide.Batch
set_option maxHeartbeats 2100000
variable {b : Batch} {k m y : ℕ}

theorem laneValid (g : b.Grid) (hk : k < b.t) (hm : b.age k ≤ max 1 m)
    (hy : y ≤ b.last) (gap : ℕ) : (b.lane k m gap y).Valid := by
  have width := g.work
  have hw : 0 < b.w := by omega
  have small : b.scale < 2^b.work := Nat.pow_lt_pow_right (by decide) g.scale
  have extra : b.scale < 2^(b.work+10) :=
    small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have lim : b.work+10 ≤ b.w := by omega
  have big : b.scale < 2^b.w := extra.trans_le (Nat.pow_le_pow_right (by decide) lim)
  have seedSmall : Below b.w (2^(b.work+10)) b.seed := by
    rw [seed,seedEq hw]
    exact vecBelow lim (fun _ _ => extra)
  have room : (b.last+1)*2^(b.work+10) ≤ 2^b.w := by
    have last : b.last+1 ≤ 2^11 := g.last
    refine (Nat.mul_le_mul_right _ last).trans ?_
    rw [←pow_add]
    have := g.shift
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨g.last,hy,by dsimp only [lane]; positivity,room,seedSmall,?_,?_,?_,?_,?_,?_⟩
  · exact le_of_eq (digitSeed hw hk big).symm
  · change b.fits b.last b.seed = true
    rw [fits,n,Nat.add_sub_cancel_left,one_mul]
    exact guardSeed hw (by omega) small
  · intro e _ v ok
    exact ((guardIff hw (by omega : b.work ≤ b.w)).mp ok).2
  · intro e _ x z le bd ok
    exact guardNarrow hw (by omega : b.work ≤ b.w) le bd ok
  · intro e _ _ v ok
    exact costBound g ok
  intro e pos le v ok z hz
  exact pointFee g hk hm hy pos le ok z hz

def checked (b : Batch) (gap : ℕ) (result : Frame) :=
  Chain (segment b.cost b.fits b.seed (b.t*b.w) gap) b.last emptyFrame result ∧
    result.2.2 = true

def value (b : Batch) (gap m : ℕ) (result : Frame) :=
  let z := roots b.seed (b.t*b.w) gap result
  if m = 0 then z.1 else z.2

theorem sideLe (g : b.Grid) (hk : k < b.t) (hm : b.age k ≤ max 1 m)
    (hy : y ≤ b.last) {gap : ℕ} {result : Frame} (ok : b.checked gap result) :
    side m b.L b.h (b.cap k) b.p gap y b.scale ≤
      digit b.w (y*b.t+k) (b.value gap m result) := by
  have v := laneValid g hk hm hy gap
  rw [value]
  split
  · exact Lane.firstRoot v ok
  rename_i ne
  exact Lane.secondRoot v ok (fun z => feeZero m _ _ _ _ _ z (by omega))

#print axioms sideLe
#print axioms laneValid
end Uniform2754.SideEval.Wide.Batch
