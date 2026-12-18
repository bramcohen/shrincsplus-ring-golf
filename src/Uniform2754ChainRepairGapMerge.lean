import Uniform2754ChainRepairGapLayout
import Uniform2754ChainRepairGapBudget
import Uniform2754ChainRepairGapSplit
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

def markers (a : Shape) (o : ℚ) :=
  ∏ z∈a.marks.toFinset,(GapEdges.aliasFee z+o*GapEdges.edge z)

theorem Prefix.pieces (e : Prefix S L H v m link) {a : Shape}
    (same : agrees S L a) {A o : ℚ} (ha : 0 ≤ A) (ho : 0 ≤ o)
    (roll : ∀ b,RawGroups.rollup H v m b ≤ A*o^b) :
    budget S L a (A*markers a o) o := by
  let D := S.image (fun t => (L t).listed)
  have good : ∀ ys∈D,Regular ys := by
    intro ys u
    obtain ⟨t,_,rfl⟩ := mem_image.mp u
    exact GapEdges.plan (L t).d
  have share : ∀ ys∈D,ys.map forget=a.marks := by
    intro ys u
    obtain ⟨t,ht,rfl⟩ := mem_image.mp u
    exact (same _ ht).2.2.2
  exact e.pooled (GapEdges.layout D a.marks good share o ho) ho ha roll a

theorem Prefix.bound (e : Prefix S L H v m link) {a : Shape}
    (same : agrees S L a) {A o c x : ℚ} (ha : 0 ≤ A) (ho : 0 ≤ o)
    (roll : ∀ b,RawGroups.rollup H v m b ≤ A*o^b)
    (hc : 1 ≤ c) (hx : 0 ≤ x) (Z : Scale) (b : ℕ) (nz : 0<x^b) :
    inputs S L c Z b ≤ (A*markers a o)*(upper a c o x (read Z b)/x^b) := by
  refine transform S L same hc ho (mul_nonneg ha ?_) hx Z b nz (e.pieces same ha ho roll)
  exact prod_nonneg fun z _ => add_nonneg (GapEdges.aliasNN z) (mul_nonneg ho
    (le_trans (by norm_num) (GapEdges.edgePos z)))
#print axioms Prefix.bound
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

