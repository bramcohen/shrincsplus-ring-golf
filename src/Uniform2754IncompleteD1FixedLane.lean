import Uniform2754IncompleteD1PinCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {k : Fin 3} {t : ℕ} {H : Ticket → Prop} {x y : Ticket} {d : ℤ}

structure FixedAt (k : Fin 3) (t : ℕ) (H : Ticket → Prop) : Prop where
  ready : Exposed k t H
  same : ∀ y y', H y → H y' → (Event.path k y).site t = (Event.path k y').site t

theorem FixedAt.pinSite (hi : t ≤ 46) (ready : Exposed k t H) (s : Site) :
    FixedAt k t (pin k t H s) :=
  ⟨pin_ready ready le_rfl hi _,fun _ _ a b => a.2.trans b.2.symm⟩

theorem FixedAt.turn (h : FixedAt k t H) (hi : t < 46) (b : Bool) :
    FixedAt k (t+1) (fun y => H y ∧ Event.turn y t = b) := by
  refine ⟨(h.ready.later (Nat.le_succ _)).both (exposedDir k hi b),?_⟩
  intro a c ha hc
  rw [Path.follows,Path.follows,h.same _ _ ha.1 hc.1,
    show (Event.path k a).dir t = (Event.path k c).dir t from ha.2.trans hc.2.symm]

theorem FixedAt.direct (h : Exposed k t H) (hi : t < 46) (visit far : Bool) :
    FixedAt k (t+1) (directPin k x H t visit far) :=
  (FixedAt.pinSite hi.le h _).turn hi _

theorem FixedAt.release (h : FixedAt k (t+1) H) (hit : H y)
    (nz : d ≠ 0) (small : d.natAbs ≤ 4)
    (site : shifted ((Event.path k x).site (t+1)) ((Event.path k y).site (t+1)) d) :
    Release k (Event.path k x) (t+1) H d := by
  refine ⟨Nat.succ_pos _,nz,small,h.ready,?_⟩
  intro v hv
  rw [h.same v y hv hit]
  exact site

#print axioms FixedAt.direct
#print axioms FixedAt.release
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
