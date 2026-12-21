import Uniform2754LightDotLoop

/-! UNTESTED. Consume the arrival word from the low end, dividing
once per field. Only active nonzero fields request a tariff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 1800000

def consumeDigits (B : ℕ) (price : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, v, i => price i (v % B) + consumeDigits B price n (v / B) (i+1)

theorem consumeDigits_eq (B : ℕ) (price : ℕ → ℕ → ℕ) (n v i : ℕ) :
    consumeDigits B price n v i =
      ∑ j ∈ range n, price (i+j) (_root_.Alias29.Radix.unpack B v j) := by
  induction n generalizing v i with
  | zero => simp [consumeDigits]
  | succ n ih =>
    rw [consumeDigits, ih, sum_range_succ', Nat.add_zero, Nat.add_comm]
    refine congrArg (· + price i (v % B)) ?_
    refine sum_congr rfl fun j _ => ?_
    rw [show _root_.Alias29.Radix.unpack B v (j+1) = _root_.Alias29.Radix.unpack B (v/B) j from rfl, show i+1+j = i+(j+1) by omega]

def sparseDot (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) :=
  let B := Paired.Duty.RefinedGate.capBase w (Event.width i) 7 q
  let v := Paired.Duty.RefinedGate.capCode w (Event.width i) 7 q
  consumeDigits B (fun x digit =>
    if w.k+w.x+x%(q+1)+x/(q+1) ≤ q then
      lanePay digit (fun _ => tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1)))
    else 0) ((q+1)^2) v 0

theorem sparseDot_eq (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) :
    sparseDot i q h j w = dotLoop i q h j w := by
  simp only [sparseDot, consumeDigits_eq, Nat.zero_add, lanePay_eq, dotLoop_eq, digitArrival]

#print axioms sparseDot_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
