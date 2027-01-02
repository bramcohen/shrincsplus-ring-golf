import Uniform2752InteriorJointPhysicalLists
import Uniform2752InteriorJointArrivalParts

/-! JointPhysicalLists2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Law
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
variable {q : ℕ} (k : Fin 3)
open Bands.Arrival.DatedOrders
open Uniform2752InteriorBandCore.Exact (Atom MaskIn forced cutTest trim rankToken block)
variable {m : ℕ} (a : Bucket q) (r : Ticket) (b : Fin 11) (d : Recipe k q)
  (sub : ∀ s : Fin 44, d.removeAt s ⊆ arrive k a r s.val)
  (p : Fin m ≃ Tagged (extrasAt k a r b d))
local notation "C" => centersAt k a r (4*b.val)
local notation "D" => Tagged (requiredAt b d)
local notation "B" => BlockNames k a r (4*b.val)

def physicalOrder : ↥C ⊕ (D ⊕ Fin m) ≃ B :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) p)).trans
    (blockParts k a r b d sub)

local notation "ord" => physicalOrder k a r b d sub p

theorem actualBirth (M : MaskIn) (u : Fin m → AllowedDay M)
    (h : ∀ x : D, M.force = x.1.val+1) (days : ∀ i, (u i).val = (p i).1) :
    nameBirth ord M u = bornAt k a r (4*b.val) := by
  funext x
  obtain ⟨y,rfl⟩ := ord.surjective x
  rw [nameBirth,Equiv.symm_apply_apply]
  rcases y with y|y|i
  · rfl
  · exact h y
  · exact congrArg (fun j : Fin 4 => j.val+1) (days i)

theorem actualPositions (M : MaskIn) (count : Fintype.card D = forced M) (F : Atom → ℚ) :
    ((trim M.after ((List.finRange (radix b.val)).flatMap
      (fun t => block M (rankToken b.val t) 1 C.card m))).map F).sum =
    (radix b.val : ℚ) * ((radix b.val : ℚ)*16)^(forced M+C.card+m) *
      avg (fun t => ∑ u, positionTest b.val M (forceList ord) (centerList ord) (extraPos ord)
        (nameBirth ord M) (cutTest M.after F) t u) := by
  have f : (forceList ord).length = forced M := by simp [forceList,count]
  have c : (centerList ord).length = C.card := by simp [centerList]
  have eq := visiblePositions b.val M (forceList ord) (centerList ord) (extraPos ord)
    (nameBirth ord M) (nameNodup ord) f (nameForce ord M) (nameCenter ord M) (nameExtra ord M) F
  rw [c] at eq
  exact eq

#print axioms actualBirth
#print axioms actualPositions
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
