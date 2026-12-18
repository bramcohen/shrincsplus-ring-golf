import Uniform2754ChainPrefixProofOpenGroup
import Uniform2754ChainPrefixProofOpenLeaf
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


namespace GapEdges


open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}
theorem segmentBill {I : Type} (hj : j < 34) (g : ℕ) {L : Finset Signature}
    (ok : admissible j n k g L) (bounded : ∀ u ∈ L, order u ≤ n)
    (visible : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, byWidth j g k n b x → A x b)
    (s : Ticket → Finset I) (v : ∀ x, I → LateCount.Full.Population k n j x)
    (cover : ∀ x b, A x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d) :
    occurrenceCost (byWidth j g) k n ≤ (∑ u ∈ L, M (order u)) * leafFactor n (j+1) := by
  refine (partialLeaf hj g visible needed _
    (fun x => groupedOpen (s x) (v x) (A x) hj g ok (cover x))).trans ?_
  rw [←mul_assoc,meanSum,mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  exact sum_le_sum fun u hu => upper _ (bounded u hu)
#print axioms segmentBill
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
