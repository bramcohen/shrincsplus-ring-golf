import Uniform2754IncompleteSideFlagCost
import Uniform2754IncompleteSideSamples

namespace Uniform2754.SideEval.Wide.Four.Spec
set_option exponentiation.threshold 1024
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

def lane (s : Spec) (gap y k : ℕ) : Lane where
  w := 128
  t := 4
  k := k
  last := s.last
  stop := y
  gap := gap
  scale := if k = 0 then 2^76 else 0
  seed := 2^76
  B := 2^88
  U := 2^78
  cost := s.cost
  fits := s.batch.fits
  f := fun _ _ => 0

variable {s : Spec} {y : ℕ}

theorem seedBelow : Below 128 (2^78) (2^76) := by
  intro i
  unfold digit
  exact lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)) (by decide)

theorem laneValid (g : s.Valid) (hy : y ≤ s.last) (gap k : ℕ) :
    (s.lane gap y k).Valid := by
  have last : s.last < 2048 := g.grid.last
  refine ⟨last,hy,by change 0 < (2:ℕ)^88; decide,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (Nat.mul_le_mul_right (2^88) (show s.last+1 ≤ 2048 from last)).trans
      (by decide : 2048*2^88 ≤ (2:ℕ)^128)
  · exact fun i => (seedBelow i).trans (by decide : (2:ℕ)^78 < 2^88)
  · change (if k = 0 then 2^76 else 0) ≤ digit 128 k (2^76)
    split
    · subst k
      decide
    exact Nat.zero_le _
  · change guard 128 ((s.last+1-s.last)*4) 78 (2^76) = true
    rw [Nat.add_sub_cancel_left]
    exact (guardIff (by decide) (by decide)).mpr ⟨by decide +kernel,seedBelow⟩
  · intro b _ v ok
    exact ((guardIff (by decide : 0 < 128) (by decide : 78 ≤ 128)).mp
      (show guard 128 ((s.n-b)*4) 78 v = true from ok)).2
  · intro b _ x z le bd ok
    exact guardNarrow (by decide : 0 < 128) (by decide : 78 ≤ 128) le bd
      (show guard 128 ((s.n-b)*4) 78 z = true from ok)
  · intro b _ _ v ok
    exact bounded g (b := b) (v := v) ok
  exact fun _ _ _ _ _ _ _ => Nat.zero_le _

theorem componentEq (g : s.Valid) {b k v : ℕ} (hk : k < 4) (hb : b ≤ y)
    (hy : y ≤ s.last) (ok : s.batch.fits b v = true) :
    digit 128 ((y-b)*4+k) (s.cost b v) = s.value b v ((y-b)*4+k) := by
  rw [costEq g ok]
  exact digitVec (fun i hi => (valueLt g ok i hi).trans (by decide)) (by unfold n; omega)

#print axioms laneValid
#print axioms componentEq
end Uniform2754.SideEval.Wide.Four.Spec
