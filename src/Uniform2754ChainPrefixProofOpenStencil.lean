import Uniform2754ChainPrefixProofOpenPriceAll
import Uniform2754ChainPrefixProofOpenInvoice
import Uniform2754HighSourceOrbitAverage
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

variable {X : Type} [DecidableEq X]



open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}

def coefficient (g : ℕ) (u : Pattern) (r : ℕ) :=
  tileFee g u * ((3*g+2).choose r : ℚ) * 4^r * (1/2:ℚ)^u.bits

def stencil (g : ℕ) (u : Pattern) (M : ℕ → ℚ) :=
  ∑ r ∈ range (3*g+2+1), coefficient g u r * M (u.degree+r)

theorem costStencil (v : LateCount.Full.Population k n j x) (g : ℕ) (u : Pattern) :
    classCost v g u = stencil g u v.price := by
  unfold classCost Tilt.binomial stencil
  rw [Int.toNat_natCast,mul_sum]
  apply sum_congr rfl
  intro r _
  unfold coefficient LateCount.Full.Population.price
  ring

theorem stencilSum {I : Type} (s : Finset I) (V : I → ℕ → ℚ) (g : ℕ) (u : Pattern) :
    ∑ i ∈ s, stencil g u (V i) = stencil g u (fun d => ∑ i ∈ s, V i d) := by
  unfold stencil
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum ..).symm

theorem stencilAverage (u : Pattern) (g : ℕ) (V : Ticket → ℕ → ℚ) (m : ℚ) :
    m * avg (fun x => stencil g u (V x)) =
    stencil g u (fun d => m * avg (fun x => V x d)) := by
  unfold stencil
  rw [meanSum,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Return.avgMultiple,mul_left_comm]

theorem boundaryBill {I : Type} (l : 32 ≤ j) (hi : j < 34) (g : ℕ) (small : g ≤ 28)
    {L : Finset Boundary} (ok : captures k n j g L)
    (visible : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, byWidth j g k n b x → A x b)
    (s : Ticket → Finset I) (v : ∀ x, I → LateCount.Full.Population k n j x)
    (cover : ∀ x b, A x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d) :
    occurrenceCost (byWidth j g) k n ≤
      (∑ u ∈ L, stencil g (u.form n) M) * leafFactor n (j+1) := by
  refine (partialLeaf hi g visible needed _
    (fun x => priceAll (s x) (v x) (A x) l hi (by exact_mod_cast small) ok (cover x))).trans ?_
  rw [←mul_assoc,meanSum,mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  refine sum_le_sum fun u _ => ?_
  simp_rw [costStencil,stencilSum]
  rw [stencilAverage]
  unfold stencil
  refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (upper _) ?_
  unfold coefficient
  exact mul_nonneg (mul_nonneg (mul_nonneg (tileNN _ _) (by positivity))
    (by positivity)) (by positivity)
#print axioms boundaryBill
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
