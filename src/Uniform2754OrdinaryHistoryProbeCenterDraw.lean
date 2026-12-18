import Uniform2754OrdinaryHistoryProbeCenterSuffix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Blend
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X I : Type} [Fintype J] {w : Path} {p : X → Path}
    (v : J → ℚ) (r : Ranks J) (S : Finset Probe)
abbrev Draw (X J : Type) := X × PhysicalRanks.Column × J

def spin : List (Blend I p w) → (List (Draw X J) → ℚ) → ℚ
  | [],f => f []
  | a::L,f =>
    ∑ i ∈ a.choices,a.pay i * ∑ z ∈ (a.row i).pool ×ˢ (univ : Finset PhysicalRanks.Column),
      (∑ j,v j * spin L (fun y => f ((z.1,z.2,j)::y)))/1020

def meets (p : X → Path) (w : Path) (x : Draw X J) :=
  fired r S w (p x.1) x.2.1 x.2.2

theorem spinBound (low : ∀ i,0 ≤ v i) (L : List (Blend I p w)) (U : Finset Probe)
    (f : List (Draw X J) → ℚ) (limit : ∀ y,f y ≤ 1)
    (pay : ∀ y,0 < f y → ∀ q ∈ U,∃ x ∈ y,q ∈ meets r S p w x) :
    spin v L f ≤ realPrice v r S L U := by
  induction L generalizing U f with
  | nil =>
    rw [spin,realPrice]
    split
    · exact limit []
    by_contra! k
    rename_i h
    obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨x,hx,_⟩ := pay [] k q hq
    exact List.not_mem_nil hx
  | cons a L ih =>
    rw [spin,realPrice]
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (a.low i hi)
    apply sum_le_sum
    intro z _
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (low j)
    apply ih _ _ (fun _ => limit _)
    intro y h q hq
    obtain ⟨g,u⟩ := mem_sdiff.mp hq
    obtain ⟨x,hx,t⟩ := pay _ h q g
    rcases List.mem_cons.mp hx with rfl|m
    · exact False.elim (u t)
    exact ⟨x,m,t⟩
#print axioms spinBound
end Blend
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
