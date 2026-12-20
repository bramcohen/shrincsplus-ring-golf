import Uniform2754HighSourceOrderedEventOrdSourceContact
import Uniform2754HighSourceOrderedEventOrdSourceHitLocation

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

theorem flight_charge {f : FrameOf} {p : Contacts.Path}
    {t a k d x v j : ℕ} {y : Fin 2049}
    (h : f.atSite a (p.site (t+a)) x)
    (hy : f.atSite (a+k) y (v*2^d+j)) (hj : j < 2^d)
    (c b : Bool) (hne : p.site (t+a+k) ≠ y)
    (he : step (p.site (t+a+k)) b = step y (f.turnBit c))
    {q : ℚ} (hn : 0 ≤ q) (hu : q ≤ 1) :
    q^(if j+c.toNat = 0 ∨ j+c.toNat = 2^d then d+1 else d) ≤
      hitWeight (residue (v*2^d+1024) (x*2^k)) (2^d+1)
        (encode k (turned f p (t+a) k)) q d := by
  have hh := flight_hit h hy c b hne he
  have hw : j+c.toNat ≤ 2^d := by cases c <;> simp <;> omega
  apply hit_charge hw _ hn hu
  rw [Nat.add_comm _ (x*2^k),show v*2^d+1024+(j+c.toNat) = v*2^d+j+(1024+c.toNat) by omega]
  exact hh

#print axioms flight_charge
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
