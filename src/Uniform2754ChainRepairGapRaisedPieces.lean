import Uniform2754ChainRepairGapRaisedBounds
import Uniform2754ChainRepairGapMerge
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


namespace Grouped
open GapEdges
variable {j : ℕ} {I J : Type} [DecidableEq J]
    {S : Finset I} {L : I → Instance n j} {H : Finset J}
    {v : J → Fin n → ℚ} {m : J → ℚ} {link : I → J}

theorem Prefix.raisedPieces (e : Prefix S L H v m link) {a : Shape}
    (same : agrees S L a) {A o : ℚ} (ha : 0 ≤ A) (ho : 0 ≤ o) {K : ℕ}
    (roll : ∀ b, K ≤ b → RawGroups.rollup H v m b ≤ A*o^b) (b : ℕ) :
    raised S L K b ≤ A * markers a o * o^b := by
  let D := S.image (fun t => (L t).listed)
  have good : ∀ ys∈D,Regular ys := by
    intro ys u
    obtain ⟨t,_,rfl⟩ := mem_image.mp u
    exact GapEdges.plan (L t).d
  have share : ∀ ys∈D,ys.map forget=a.marks := by
    intro ys u
    obtain ⟨t,ht,rfl⟩ := mem_image.mp u
    exact (same _ ht).2.2.2
  have t : (∑ u∈groups S L,(1/2:ℚ)^u.bits*o^u.degree) ≤ markers a o :=
    RawGroups.layoutBound (GapEdges.layout D a.marks good share o ho)
  refine (e.raisedBound K b).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left t ha) (pow_nonneg ho b)))
  rw [portion,mul_sum,sum_mul]
  refine sum_le_sum fun u _ => ?_
  split
  · rename_i h
    refine (mul_le_mul_of_nonneg_left (roll _ h) (by positivity : 0 ≤ (1/2:ℚ)^u.bits)).trans ?_
    rw [pow_add]
    exact le_of_eq (by ring)
  positivity

theorem Prefix.raisedMass (e : Prefix S L H v m link) {a : Shape}
    (same : agrees S L a) (s : Finset Spot) (sub : s ⊆ slotsHere a.g a.h)
    {A o : ℚ} (ha : 0 ≤ A) (ho : 0 ≤ o)
    (roll : ∀ b, s.card ≤ b → RawGroups.rollup H v m b ≤ A*o^b) :
    (∑ i∈S,(L i).mult*(L i).d.mass s) ≤
      A * markers a o * Extra.roll o (SheetMass.slotRate a.y) a.marks s := by
  exact (raisedInputs same s sub).trans (SheetMass.compare _ _ _ fun b _ =>
    e.raisedPieces same ha ho roll b)
#print axioms Prefix.raisedMass
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

