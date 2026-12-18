import FlowCanonical
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

-- Stage-specific powers of two keep the two masses representable.
variable (e : ℕ → ℕ) (w : Kernel)
def amplified : Kernel where
  edge := fun t k r i d => (2:ℚ)^(e t) * w.edge t k r i d
  pos := fun t k r i d => mul_nonneg (by positivity) (w.pos t k r i d)

def bits : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,t => e t + bits n (t+1)

variable (q : ℕ) (seven : Bool) (f : ℕ → Curve)
theorem amplifiedDP (n t : ℕ) (a : State) (j : ℕ) :
    dp q seven (amplified e w) f n t a j =
    2^(bits e n t) * dp q seven w f n t a j := by
  induction n generalizing t a j with
  | zero => simp [dp,bits]
  | succ n ih =>
    rw [dp,dp,bits,pow_add,mul_sum]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    rw [ih]
    simp only [stepFee,amplified]
    ring

theorem amplifiedTotal :
    total q seven (amplified e w) f = 2^(bits e 14 0) * total q seven w f := by
  rw [total,total,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [amplifiedDP]
  ring

def adjusted (c : Table) := quotePrice c q / 2^(bits e 14 0)

theorem adjustedUpper (c : Table) (h : Fits c q seven (amplified e w) f) :
    total q seven w f ≤ adjusted e q c := by
  apply (le_div_iff₀ (by positivity : (0:ℚ) < 2^(bits e 14 0))).2
  rw [mul_comm,←amplifiedTotal]
  exact certified _ _ _ _ _ h

def schedule (t : ℕ) := if t=0 then 5 else if t=2 then 9 else 7
theorem scheduleBits : bits schedule 14 0 = 98 := by decide

#print axioms adjustedUpper
end
end Short2755.Primary.Trio.Track.Block.Flow
