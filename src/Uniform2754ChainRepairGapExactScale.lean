import Uniform2754ChainRepairGapExactDegree
import Uniform2754ChainRepairGapExactReuse
import Uniform2754ChainRepairGapUplift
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

theorem gradesNN {a : Shape} {K : ℕ} {M : ℕ → ℚ} (nn : ∀ h,0 ≤ M h) (b : ℕ) :
    0 ≤ grades a K M b := by
  refine sum_nonneg fun t _ => mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => GapEdges.aliasNN _)
    (prod_nonneg fun z _ => le_trans (by norm_num) (GapEdges.edgePos z))) ?_
  split
  · exact nn _
  exact le_rfl

theorem Prefix.gradeCap (e : Prefix S L H v m link) {a : Shape} (same : agrees S L a)
    {M : ℕ → ℚ} {C : ℚ} (nc : 0 ≤ C) (nn : ∀ h,0 ≤ M h)
    (roll : ∀ b, RawGroups.rollup H v m b ≤ C*M b) (K b : ℕ) :
    raised S L K b ≤ C * grades a K M b := by
  refine (e.raisedBound K b).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (portionBound same K M nn b) nc))
  unfold portion
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  split
  · rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (roll _) (by positivity)
  rw [mul_zero]

theorem Prefix.low (e : Prefix S L H v m link) {a : Shape} (same : agrees S L a)
    {M : ℕ → ℚ} {C : ℚ} (nc : 0 ≤ C) (nn : ∀ h,0 ≤ M h)
    (roll : ∀ b, RawGroups.rollup H v m b ≤ C*M b)
    (s : Finset Spot) (sub : s ⊆ slotsHere a.g a.h)
    (B : Spot → ℚ) (b : ∀ u,0 ≤ B u)
    (sites : ∀ u∈a.marks,(∑ z∈s,SheetMass.slotRate a.y u z) ≤ B u) :
    (∑ i∈S,(L i).mult*(L i).d.mass s) ≤
      C * SheetMass.reuse B (grades a s.card M) a.marks s.card := by
  have scale (l : List Spot) (r : ℕ) :
      SheetMass.reuse B (fun b => C * grades a s.card M b) l r =
        C * SheetMass.reuse B (grades a s.card M) l r := by
    induction l generalizing r with
    | nil => rfl
    | cons u l ih =>
      rw [SheetMass.reuse,SheetMass.reuse,ih,ih,mul_add,mul_left_comm (if r=0 then 0 else B u)]
  rw [←scale]
  exact (raisedInputs same s sub).trans (SheetMass.reuseBound b
    (fun _ => mul_nonneg nc (gradesNN nn _)) _ _ sites (fun _ _ => e.gradeCap same nc nn roll _ _))
#print axioms Prefix.low
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

