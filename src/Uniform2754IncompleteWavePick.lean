import Uniform2754IncompleteWaveSlipPoint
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
namespace Slip

structure Selected (z : Slip n) (j : Fin n) (t : Test) (X : Finset (Fin n)) : Prop where
  mem : j ∈ X
  fits : ∀ P, z.fits P → P t X
  point : ∀ back, z.point j back = t.point back
  part : j ∈ z.part t.isEarly

theorem selected {j : Fin n} {z : Slip n} (mem : j ∈ z.names) :
    ∃ t X, z.Selected j t X := by
  induction z with
  | empty => exact (notMem_empty _ mem).elim
  | pick t X =>
    exact ⟨t,X,mem,fun _ p => p,fun _ => rfl,by simpa [part] using (show j ∈ X from mem)⟩
  | scale _ u ih | side _ u ih =>
    obtain ⟨t,X,h⟩ := ih mem
    exact ⟨t,X,h.mem,fun P p => h.fits P p,h.point,h.part⟩
  | pair u v ih jh =>
    by_cases a : j ∈ u.names
    · obtain ⟨t,X,h⟩ := ih a
      refine ⟨t,X,h.mem,fun P p => h.fits P p.1,?_,mem_union_left _ h.part⟩
      intro back
      rw [point,if_pos a,h.point]
    obtain ⟨t,X,h⟩ := jh ((mem_union.mp mem).resolve_left a)
    refine ⟨t,X,h.mem,fun P p => h.fits P p.2,?_,mem_union_right _ h.part⟩
    intro back
    rw [point,if_neg a,h.point]

#print axioms selected
end Slip
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
