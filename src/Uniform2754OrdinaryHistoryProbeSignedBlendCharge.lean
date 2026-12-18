import Uniform2754OrdinaryHistoryProbeSignedBlend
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
variable {J X I : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)
def reserved : List (Blend I p w) → Prop
  | [] => True
  | a::L => (32+6*((L.length+1:ℕ):ℚ))*a.b ≤ a.M ∧ reserved L

variable {hit : Report (entire w) → Finset Probe} {fire : Leaf w J → Finset Probe}
  (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
  (ok : Fits w hit) (sub : ∀ x j,fire (x,j) ⊆ hit x)

include tot low
theorem lifts (L : List (Blend I p w)) :
    List.Forall₂ (Signed.Lift (none,j0)) (L.map (source j0 v)) (L.map (price j0 v)) := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons a L ih => exact List.Forall₂.cons (a.lift j0 v tot low) ih

include ok sub
theorem enough (L : List (Blend I p w)) (bound : reserved L) :
    Signed.Ready fire (none,j0) 1 (L.map (price j0 v)) := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    rw [List.map_cons,Signed.Ready,List.length_map]
    exact ⟨Signed.Good.tagged hit none j0 v tot low
      (signedOK ok (a.positive) bound.1) (scope ok).dark sub, ih bound.2⟩

theorem guardedPrice (L : List (Blend I p w)) (bound : reserved L)
    (special : Blend I p w) (S : Finset Probe) :
    Signed.eval fire ((special::L).map (source j0 v)) S ≤
    Signed.eval fire ((special::L).map (price j0 v)) S := by
  have dark : fire (none,j0) = ∅ :=
    subset_empty.mp ((sub none j0).trans (scope ok).dark.le)
  exact Signed.special fire (none,j0) dark (lifts j0 v tot low L)
    (enough j0 v tot low ok sub L bound) (special.lift j0 v tot low) S
omit tot low ok sub in
theorem transform (hit : Leaf w J → Finset Probe) (dark : hit (none,j0)=∅) (S : Finset Probe) (L : List (Blend I p w)) :
    Signed.eval hit (L.map (price j0 v)) S =
      Signed.mix (L.map fees) (diff (moment j0 v hit S)) 0 := by
  have price : L.map (price j0 v) =
      (L.map fees).map (Signed.adjust (none,j0) (delta j0 v w)) := by
    rw [List.map_map]
    exact List.map_congr_left fun a _ => adjustPrice j0 v a
  have h (i : ℕ) : Signed.eval hit (List.replicate i (delta j0 v w)) S =
      diff (moment j0 v hit S) i := by
    have eq := Signed.collect hit (none,j0) dark (homogeneous j0 v w)
        (List.replicate i (-2036,2048)) S
    rw [List.map_replicate] at eq
    exact eq
  rw [price,Signed.collect hit (none,j0) dark]
  simp_rw [h]
#print axioms guardedPrice
#print axioms transform
end Blend
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
