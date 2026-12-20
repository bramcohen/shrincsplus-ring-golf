import Uniform2754IncompleteWaveAnchor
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
open Terminal
namespace Itinerary
variable {i : Itinerary n} {k : Fin 3} {r : Ticket} {b : Bucket n} {a : Ending n} {j : Fin n}

theorem Closed.landing (c : i.Closed k r b a) (m : j ∈ i.last.c.Z) :
    Landing k 36 r (b j) (a.e.2 j) := by
  have fresh := m
  rw [c.fin.older,mem_sdiff] at fresh
  have h := c.fin.ending.contacts j fresh.1
  refine ⟨⟨h.1.2.1,h.2⟩,h.1.1,?_⟩
  rcases h.1.2.2 with center|band
  · have e := h.2.1
    rw [center.1,center.2,Nat.add_zero] at e
    simp only [FrameOf.atSite,Geometry.orient,Bool.false_eq_true,if_false,
      size,pow_zero,one_mul,Geometry.same] at e
    apply (fresh.2 _).elim
    exact mem_filter.mpr ⟨mem_univ _,Fin.ext (by
      have := ((Event.path k r).site 36).isLt
      have := ((Event.path k (b j)).site 36).isLt
      omega)⟩
  refine ⟨(a.e.2 j).offset-1024,by omega,by omega,?_⟩
  rw [show 1024+((a.e.2 j).offset-1024)=(a.e.2 j).offset by omega]
  rfl

#print axioms Closed.landing
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
