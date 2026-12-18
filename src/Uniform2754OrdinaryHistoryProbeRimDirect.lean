import Uniform2754OrdinaryHistoryProbeRimAlign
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

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcdirectProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

variable {j : J} {c : PhysicalRanks.Column}

omit [Fintype J] in
theorem directIff (start : a.site 36=w.site 36) (lo : 36≤t) (hi : t<44)
    {ys : List Bool} (len : ys.length=45-t) :
    serves w ranks a c j (.later t ys) ↔
      (∀ i,36 ≤ i → i < t → a.dir i=w.dir i) ∧
      (a.dir t≠w.dir t ∨ ranks.goal t≤ranks.helper j t) := by
  rw [←aligned start lo (by omega)]
  constructor
  · intro h
    rcases centerDirect ranks start h with ⟨_,m⟩|⟨_,m,k⟩
    · change a.site (t+1)=step (w.site t) (!(w.dir t)) at m
      rw [Path.follows] at m
      obtain ⟨p,q⟩ := childTogether start lo (by omega) m
      exact ⟨p,Or.inl (by rw [q];simp)⟩
    change step (a.site t) (!(a.dir t))=step (w.site t) (!(w.dir t)) at m
    exact ⟨(childTogether start lo (by omega) m).1,Or.inr k⟩
  rintro ⟨h,k⟩
  refine ⟨lo,hi,len,Or.inl ?_⟩
  by_cases e : a.dir t=w.dir t
  · right
    refine ⟨(),?_,k.resolve_left (not_not.mpr e)⟩
    change step (a.site t) (!(a.dir t))=step (w.site t) (!(w.dir t))
    rw [h,e]
  left
  refine ⟨(),?_⟩
  change a.site (t+1)=step (w.site t) (!(w.dir t))
  have l : a.dir t= !(w.dir t) := by cases p : a.dir t <;> cases q : w.dir t <;> simp_all
  rw [Path.follows,h,l]
#print axioms directIff
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
