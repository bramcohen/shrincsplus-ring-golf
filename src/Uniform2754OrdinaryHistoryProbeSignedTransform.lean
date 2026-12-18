import Uniform2754OrdinaryHistoryProbeSignedMix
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

variable {J X : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)
def weights (a : Account p w) : ℚ × ℚ := (a.M-12*a.A true,a.A true)
def homogeneous (w : Path) : Leaf w J → ℚ := Signed.tag none j0 v (model (entire w) 2048)
def delta (w : Path) : Leaf w J → ℚ := Signed.adjust (none,j0) (homogeneous j0 v w) (-2036,2048)

theorem adjustPrice (a : Account p w) :
    a.price j0 v = Signed.adjust (none,j0) (delta j0 v w) (weights a) := by
  funext x
  rcases x with ⟨_|x,j⟩
  · by_cases e : j=j0
    · subst j
      simp only [Account.price,Signed.tag,table,Signed.signed,model,Signed.conditional,
        Signed.adjust,delta,homogeneous,weights,if_true]
      ring
    simp [Account.price,Signed.tag,table,Signed.signed,model,Signed.conditional,
      Signed.adjust,delta,homogeneous,weights,e]
  simp [Account.price,Signed.tag,table,Signed.signed,model,Signed.conditional,
    Signed.adjust,delta,homogeneous,weights]
  ring

variable {B : Type} [DecidableEq B] (hit : Leaf w J → Finset B)
def moment (S : Finset B) (i : ℕ) :=
  Signed.eval hit (List.replicate i (homogeneous j0 v w)) S
def diff (f : ℕ → ℚ) (i : ℕ) := Signed.mix (List.replicate i (-2036,2048)) f 0

theorem transform (dark : hit (none,j0)=∅) (S : Finset B) (L : List (Account p w)) :
    Signed.eval hit (L.map (Account.price j0 v)) S =
      Signed.mix (L.map weights) (diff (moment j0 v hit S)) 0 := by
  have price : L.map (Account.price j0 v) =
      (L.map weights).map (Signed.adjust (none,j0) (delta j0 v w)) := by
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
#print axioms transform
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
