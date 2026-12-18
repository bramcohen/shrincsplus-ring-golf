import Uniform2754DeltaReturn
import Alias29ContactsPairJoint

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
open Contacts DeltaReturn
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

/-- A single peak applies to all candidate entry slots of one released owner. -/
def spike (peak j : ℕ) : ℕ :=
  if j < peak then 0 else if j = peak then 4 else if j = peak+1 then 2 else 1

def peak (age i : ℕ) := 10+i - 4*age

def fee (age i rad j : ℕ) :=
  if age ≤ blocks i rad then 0
  else if age = blocks i rad + 1 then spike (peak age i) j
  else if age = blocks i rad + 2 ∧ j=0 then 2 else 1

theorem peakSmall {age i rad : ℕ} (e : age = blocks i rad + 1) (hi : i < 4) :
    peak age i < 4 := by
  unfold peak; unfold blocks at e; split at e <;> omega

theorem feeAt {age i rad j n : ℕ} (hi : i < 4) (hj : j < 4)
    (elapsed : i+1+n=4*age+j) (r : rad=1 ∨ rad=2)
    (separated : 9 ≤ n) (allowed : blocks i rad < age) :
    rate rad n ≤ fee age i rad j := by
  rw [fee,if_neg (by omega)]
  split
  · unfold spike peak rate
    split_ifs <;> omega
  · unfold blocks at *
    split_ifs at * <;> unfold rate <;> split_ifs <;> omega

theorem contact {a w : Path} {s i rad n age j : ℕ}
    (old : Released a w s rad) (r : rad=1 ∨ rad=2)
    (hit : Demand a w (s+n)) (hi : i < 4) (hj : j < 4)
    (elapsed : i+1+n=4*age+j) :
    blocks i rad < age ∧
    ceiling (2^n)*4096 ≤ fee age i rad j * (2*2^n) := by
  obtain ⟨e,_,_,_,_,h⟩ := return_bound old r hit hi hj elapsed
  exact ⟨e,h.trans (Nat.mul_le_mul_right _ (feeAt hi hj elapsed r
    (ageNarrow old (by omega) hit).1 e))⟩

def ordinary : Status → Prop
  | .released _ _ rad tag => (rad = 1 ∨ rad = 2) ∧ tag = true
  | _ => True

def rateAt (u b j : ℕ) : Status → ℚ
  | .centered => 1
  | .pending => startRate u b
  | .released a i rad _ => (fee (b-a) i rad j : ℚ) / 4096

def price (g : Status) (u b : ℕ) (r : Choice) : ℚ :=
  if r.shape = .dark then 1 else rateAt u b r.shape.first g * (r.shape.atom 1).copies / 16

theorem pricePos (g : Status) (u b : ℕ) (r : Choice) : 0 ≤ price g u b r := by
  cases g <;> simp only [price,rateAt,startRate] <;> split <;> positivity

#print axioms contact
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
