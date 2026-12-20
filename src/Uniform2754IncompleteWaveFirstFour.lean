import Uniform2754IncompleteWaveSlipTags
import Uniform2754IncompleteWaveEarly
import Uniform2754IncompleteWaveSlipParts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
variable {k : Fin 3} {w : Path} {b : Bucket n} {B i : ℕ} {inner : Bool}
  {X : Finset (Fin n)} {a : Fin n}

theorem siteFirst {r : ℕ} {x : ℤ} (lo : 1 ≤ i) (hi : i+r ≤ 4)
    (site : siteAt (Event.tapes k b) w B i inner r x a) : firstFour (Event.path k (b a)) w B := by
  refine ⟨B+i-1,r,x,by omega,by omega,?_,presentEdge (depthTime inner (B+i)) site⟩
  unfold Partial.markAt
  rw [Nat.sub_add_cancel (by omega : 1 ≤ B+i)]
  exact site.2.1

theorem Test.first {t : Test} (h : t.tagged B) (ok : siteTest (Event.tapes k b) w B t X)
    (m : a ∈ X) (early : t.isEarly = true) : firstFour (Event.path k (b a)) w B := by
  cases t with
  | central i inner date =>
    obtain ⟨lo,hi,opt,_⟩ := h
    obtain ⟨_,y,rfl,r,l,u⟩ := ok
    rw [mem_singleton.mp m]
    apply siteFirst lo _ u
    cases inner <;> simp at l opt <;> omega
  | band i inner d wt count =>
    obtain ⟨lo,_,_,_,_,eq⟩ := h
    obtain ⟨r,l,x,u,_⟩ := ok.2 a m
    change wt.e = true at early
    rw [eq,decide_eq_true_eq] at early
    exact siteFirst lo (by omega) u

theorem Slip.first {s : Slip n} (h : s.tagged B) (ok : s.fits (siteTest (Event.tapes k b) w B))
    (m : a ∈ s.part true) : firstFour (Event.path k (b a)) w B := by
  induction s with
  | empty => simp [part] at m
  | pick t X =>
    rw [part] at m
    split at m
    next e => exact Test.first h ok m e
    simp at m
  | side c u ih | scale c u ih => exact ih h ok m
  | pair u v ih jh =>
    rcases mem_union.mp m with a | a
    · exact ih h.1 ok.1 a
    exact jh h.2 ok.2 a

#print axioms Slip.first
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
