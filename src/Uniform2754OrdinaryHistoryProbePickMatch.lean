import Uniform2754OrdinaryHistoryProbePickMenuMean
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



theorem upTo (a w : Path) (y z : List Bool) (s : ℕ) (hs : s ≤ 32) (r : Run)
    (h : Models a w s r) : Models a (futurePath w y z false false) s r := by
  refine ⟨h.1,?_⟩
  intro t ht
  have lo : s+t < 36 := by omega
  rw [← h.2 t ht]
  have dir : (futurePath w y z false false).dir (s+t)=w.dir (s+t) := by
    simp only [futurePath,if_pos lo]
  simp only [slot,event,through36 _ _ _ _ _ _ lo.le,dir]

theorem matchFuture (a w : Path) (y z : List Bool) (r : Choice)
    (h : Choice.Matches a w 28 r) : Choice.Matches a (futurePath w y z false false) 28 r := by
  refine ⟨upTo a w y z 28 (by decide) r.run h.1,?_⟩
  cases r with
  | plain r => trivial
  | muted i outer bit =>
    obtain ⟨-,m,u,g,p⟩ := h
    have lo : 28+i < 36 := by omega
    have dir (t : ℕ) (ht : t<36) : (futurePath w y z false false).dir t=w.dir t := by
      simp only [futurePath,if_pos ht]
    exact ⟨m,u,by rw [through36 _ _ _ _ _ _ lo.le,dir (28+i-1) (by omega)];exact g,
      by rw [dir _ lo];exact p⟩

#print axioms matchFuture
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
