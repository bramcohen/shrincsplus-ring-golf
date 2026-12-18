import Uniform2754ChainPrefixProofOpenFinite

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}





open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}




theorem gapShiftOff (g n d : ℕ) (M : ℕ → ℚ) (hi : n < d) :
    gapShifted g d (confined n M) = 0 := by
  have no (r : ℕ) : confined n M (d+r)=0 := if_neg (by omega)
  simp [gapShifted,Tilt.binomial,no]

theorem limit134 (g n : ℕ) (M : ℕ → ℚ) {C : ℚ} (hc : 0 ≤ C)
    (bound : ∀ d ≤ n, gapShifted g d (confined n M) * 134^d ≤ C) (d : ℕ) :
    gapShifted g d (confined n M) ≤ C * (1/134:ℚ)^d := by
  by_cases h : d ≤ n
  · rw [div_pow,one_pow,←mul_div_assoc,mul_one]
    exact (le_div_iff₀ (by positivity : (0:ℚ) < 134^d)).mpr (bound d h)
  rw [gapShiftOff _ _ _ _ (by omega)]
  positivity

theorem gapShiftSum {I : Type} (s : Finset I) (g d : ℕ) (V : I → ℕ → ℚ) (w : I → ℚ) :
    (∑ i ∈ s, w i * gapShifted g d (V i)) =
      gapShifted g d (fun t => ∑ i ∈ s, w i * V i t) := by
  unfold gapShifted Tilt.binomial
  simp_rw [←mul_div_assoc,mul_sum]
  rw [←sum_div,sum_comm]
  exact congrArg (fun a : ℚ => a/5^(g+1)) (sum_congr rfl fun r _ =>
    sum_congr rfl fun i _ => by ring)
#print axioms limit134
#print axioms gapShiftSum
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
