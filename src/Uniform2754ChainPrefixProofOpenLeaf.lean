import Uniform2754ChainPrefixProofOpenPrice
import Uniform2754ChainLateProofMoment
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


open LateCount Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}
theorem partialLeaf (hj : j < 34) (g : ℕ)
    (visible : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, byWidth j g k n b x → A x b)
    (F : Ticket → ℚ)
    (pay : ∀ x, probability (fun b => A x b ∧ unfinished k n j g b x) ≤ F x) :
    occurrenceCost (byWidth j g) k n ≤
      Load.unitCap k * (avg F * leafFactor n (j+1)) := by
  let E := fun (b : Bucket n) (x : Ticket) => A x b ∧ unfinished k n j g b x
  have seenE (b : Bucket n) : Exposed k (j+1) (E b) := by
    rintro a ha z x d ⟨h,y,xs,ys,e,m,w⟩
    refine ⟨visible b a ha z x d h,y,xs,ys,?_,m,w⟩
    rw [frame_eq k (by omega) ha]
    exact e
  have cap (b : Bucket n) :
      probability (fun x => byWidth j g k n b x) ≤ probability (E b) * leafFactor n (j+1) := by
    apply leaf b (seenE b) (by omega)
    exact fun x e => ⟨⟨needed b x e,e.2⟩,e.1.1.1.2⟩
  rw [occurrenceCost,avgTimes]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  refine (avgMono cap).trans ?_
  simp_rw [mul_comm (probability _),avgTimes]
  rw [mul_comm (avg _)]
  apply mul_le_mul_of_nonneg_left _ (by unfold leafFactor; positivity)
  unfold probability
  rw [swapAvg (fun b x => Masks.ind (E b x))]
  exact avgMono pay
#print axioms partialLeaf
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
