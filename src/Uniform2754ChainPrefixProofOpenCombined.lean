import Uniform2754ChainPrefixProofOpenAllDays
import Uniform2754ChainPrefixProofOpenScale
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






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk


variable {g : ℕ} {y : ℤ} {p : ℚ}



theorem pooledSections {I : Type} (s : Finset I) (V : I → ℕ → ℚ) (w : I → ℚ)
    (L : Finset Boundary) (g : ℕ) :
    (∑ i ∈ s, w i * ∑ u ∈ L, gapAmount g (V i) u) =
    ∑ u ∈ L, gapAmount g (fun d => ∑ i ∈ s, w i * V i d) u := by
  simp only [gapAmount,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [←gapShiftSum,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem bulkSections {I : Type} (s : Finset I) (V : I → ℕ → ℚ) (w : I → ℚ)
    (L : Finset Boundary) (g : ℕ) {C : ℚ} (hc : 0 ≤ C)
    (env : ∀ d, gapShifted g d (fun t => ∑ i ∈ s, w i * V i t) * 134^d ≤ C)
    {bill : ℚ} (h : (∑ u ∈ L, sectionWeight g (1/134) u) ≤ bill) :
    (∑ i ∈ s, w i * ∑ u ∈ L, gapAmount g (V i) u) ≤ C * bill := by
  rw [pooledSections]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hc)
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [exactSection,gapAmount,mul_left_comm C,div_pow,one_pow,← mul_div_assoc C,mul_one]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (env _)) (flaggedNN g u)
#print axioms bulkSections
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
