import Uniform2754OrdinaryHistoryProbeOneMore
import Uniform2754OrdinaryHistoryDrawFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial

def frontier (w : Path) (n : ℕ) (y : Site) :=
  ∃ b : Site,reaches (w.site 36).val n b.val ∧ AliasSite y b

variable {i j n : ℕ} {a w : Path} {x : ℤ} {y : Site}
theorem frontierCone (e : frontier w n y) (hi : i < 36) :
    ∃ z, size (36-(i+1)+n) ≤ z ∧ z ≤ 2*size (36-(i+1)+n) ∧
      (frame w i).atSite (36-(i+1)+n) y (1024+z) := by
  obtain ⟨b,r,c⟩ := e
  obtain ⟨s,l,u,v⟩ := positionCone w i (36-(i+1))
  rw [show i+1+(36-(i+1))=36 by omega] at v
  let f := frame w i
  have p := FrameOf.reachFrom v (orientReach f.reverse f.site.val (36-(i+1)) r)
  obtain ⟨z,lo,hi',t⟩ := centeredBefore p l u
  change Geometry.same z (orient (frame w i).reverse _ _ _) at t
  cases d : (frame w i).reverse <;> rcases c with c|c
  all_goals
    simp only [FrameOf.atSite,orient,d,Bool.false_eq_true,↓reduceIte,Geometry.same,f] at t c ⊢
    first | exact ⟨z,lo,hi'.le,by omega⟩ | exact ⟨z+1,by omega,by omega,by omega⟩

theorem delay (e : frontier w n (a.site (36+n))) (hi : i<36)
    (m : markAt a w i j x) (sm : x < size j) (l : j ≤ 8) :
    i+1+9 ≤ 36+n ∧ (i+1+9 = 36+n → x=0) := by
  obtain ⟨z,lo,up,h⟩ := frontierCone e hi
  rw [show 36+n=i+1+(36-(i+1)+n) by omega] at h
  have t := coexist (a:=a) (i:=i+1) m.2.2 h
  have v := (laterMarker l m.1 m.2.1 lo up t).resolve_left (fun q => sm.ne q.2.1)
  exact ⟨by omega,fun r => v.2 (by omega)⟩
#print axioms delay
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
