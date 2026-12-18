import Uniform2754OrdinaryHistoryProbeSeamColumn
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

abbrev Point := Fin 10 × Site
abbrev Pattern (p : Point) := PhysicalRanks.Column × (Fin (8-p.1.val) → Bool)
abbrev Atom (R : Finset Point) := Σ x : R,Pattern x.val
abbrev Report (R : Finset Point) := Option (Atom R)
def selectedSite (a : Path) (c : PhysicalRanks.Column) (r : Point) :=
  extendedSite a c (36+r.1.val)=r.2

def report (R : Finset Point) (a : Path) (c : PhysicalRanks.Column) : Report R :=
  if h : ∃ x : R,selectedSite a c x.val then
     some ⟨h.choose,c,tailBits a h.choose.val.1.val⟩ else none

variable {R : Finset Point} {a : Path} {c : PhysicalRanks.Column} {r : Atom R}

theorem active (e : report R a c = some r) :
    selectedSite a c r.1.val ∧ c=r.2.1 ∧ tailBits a r.1.val.1.val=r.2.2 := by
  unfold report at e
  split at e
  · rename_i h
    apply Option.some.inj at e
    subst r
    exact ⟨h.choose_spec,rfl,rfl⟩
  contradiction

variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {A : Bool → ℚ}

def frequency (R : Finset Point) (p : X → Path) (U : Finset X) (x : Report R) : ℚ :=
  (((U ×ˢ (univ : Finset PhysicalRanks.Column)).filter fun q =>
    report R (p q.1) q.2=x).card:ℚ)/1020

theorem freqCap (h : Law p w U A)
    (front : frontier w r.1.val.1.val r.1.val.2) :
    frequency R p U (some r) ≤ A true / (2^(8-r.1.val.1.val) * 1020) := by
  let B := U.filter fun x => selectedSite (p x) r.2.1 r.1.val ∧
    tailBits (p x) r.1.val.1.val=r.2.2
  have sub : ((U ×ˢ (univ : Finset PhysicalRanks.Column)).filter fun q =>
      report R (p q.1) q.2=some r) ⊆ B ×ˢ {r.2.1} := by
    rintro ⟨x,c⟩ hx
    obtain ⟨l,t⟩ := mem_filter.mp hx
    obtain ⟨e,g,f⟩ := active t
    change c = r.2.1 at g
    subst c
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp l).1,e,f⟩,mem_singleton_self _⟩
  have k (x y : ℚ) : x / (y * 1020) = x / y / 1020 := by ring
  rw [frequency,k]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have b := card_le_card sub
  rw [card_product,card_singleton,mul_one] at b
  exact (Nat.cast_le.mpr b).trans (columnCap h front r.2.2 r.2.1
    (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2))
#print axioms freqCap
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
