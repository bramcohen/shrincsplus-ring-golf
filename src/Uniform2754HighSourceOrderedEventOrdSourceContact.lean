import Uniform2754OrdinaryHistoryWindow
import Uniform2754HighSourceOrderedEventOrdSourceHits

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

theorem flight_hit {f : FrameOf} {p : Contacts.Path} {t d k x z : ℕ} {y : Fin 2049}
    (h : f.atSite d (p.site (t+d)) x) (hy : f.atSite (d+k) y z)
    (c b : Bool) (hne : p.site (t+d+k) ≠ y)
    (he : step (p.site (t+d+k)) b = step y (f.turnBit c)) :
    x*2^k + encode k (turned f p (t+d) k) ≡ z + (1024+c.toNat) [MOD 2049] := by
  have hp := Reentry.Ordinary2754.Triple.flight h k
  have ht := f.otherSite hy c b hne he
  unfold FrameOf.atSite Geometry.same at hp ht
  unfold Nat.ModEq
  omega

theorem contact_mem {f : FrameOf} {p : Contacts.Path} {t d k x z : ℕ} {y : Fin 2049}
    (h : f.atSite d (p.site (t+d)) x) (hy : f.atSite (d+k) y z)
    (c b arrive : Bool) (hne : p.site (t+d+k) ≠ y)
    (he : step (p.site (t+d+k)) b = step y (f.turnBit (if arrive then c else !c))) :
    encode k (turned f p (t+d) k) ∈ hits (2*z+c.toNat) x (2^k) arrive := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (small _ _),?_⟩
  have hh := flight_hit h hy _ b hne he
  have hd : (2*z+c.toNat)/2 + targetDelta arrive ((2*z+c.toNat)%2) =
      z+(1024+(if arrive then c else !c).toNat) := by
    cases c <;> cases arrive <;> simp [targetDelta] <;> omega
  rw [hd]
  exact hh

#print axioms contact_mem
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
