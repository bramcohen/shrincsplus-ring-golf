import Uniform2754OrdinaryHistoryProbeRimTag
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

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

def badge (t : ℕ) (b : Bool) : Finset Probe :=
  if b then {Probe.later t (List.replicate (45-t) false)} else ∅

def mask (B : Finset Probe) (g : ℕ → Bool) (t : ℕ) : ℕ → Finset Probe
  | 0 => B
  | n+1 => badge t (g t) ∪ mask B g (t+1) n

theorem canonTree (t : ℕ) (x : Leaves) :
    canon (Seam.Tree.family t (Seam.Tree.paths x)) = badge t (wire x).1 := by
  ext q
  by_cases h : (wire x).1=true
  · obtain ⟨y,hy⟩ := (Seam.Tree.live x).mp h
    simp only [canon,Seam.Tree.family,image_image,Function.comp_apply,tag,badge,h,if_true,mem_singleton]
    constructor
    · rintro hq
      obtain ⟨ys,_,rfl⟩ := mem_image.mp hq
      rfl
    rintro rfl
    exact mem_image.mpr ⟨y,hy,rfl⟩
  have e : Seam.Tree.paths x = ∅ := not_nonempty_iff_eq_empty.mp (mt (Seam.Tree.live x).mpr h)
  simp [canon,Seam.Tree.family,e,badge,h]

theorem guardCanon (h : ∀ q ∈ R,∀ k,future k q) :
    canon R=R := by
  have e (q : Probe) (hq : q ∈ R) : tag q=q := by
    cases q with
    | early | cover | last => rfl
    | later s ys =>
      have k : s+1 ≤ s := h _ hq (s+1)
      omega
  rw [canon]
  ext q
  constructor
  · intro hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    rw [e _ hp]
    exact hp
  exact fun hq => mem_image.mpr ⟨q,hq,e q hq⟩

theorem allMasks (X : ℕ → Leaves) (t n : ℕ) (h : ∀ q ∈ R,∀ k,future k q)
    :
    canon (pickups X R t n)=mask R (fun i => (wire (X i)).1) t n := by
  induction n generalizing t with
  | zero => exact guardCanon h
  | succ n ih =>
    have add (Y Z : Finset Probe) : canon (Y ∪ Z) = canon Y ∪ canon Z := image_union ..
    rw [pickups,mask,add,canonTree,ih]
#print axioms allMasks
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
