import Uniform2754OrderedOwnerStrict
import Uniform2754OrderedOwnerEdge
import Uniform2754OrderedOwnerDirect
import Uniform2754OrderedLaneAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}


namespace Offers

open Reentry.Partial.Ordered
open _root_.Uniform2754.OrderedAssign
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {D : Finset Seed} {P : ℚ} {r : Run} {visit : Visit} {i j δ L : ℕ} {ξ : ℤ}


variable {cut d : ℕ}

structure Edge (w : Contacts.Path) (D : Finset Seed) (i j cut : ℕ) (P : ℚ) : Prop where
  short : j ≤ 9
  before : cut < 36
  fixed : ∀ a ∈ D, ∀ b ∈ D, (play a).site (i+1+j) = (play b).site (i+1+j)
  sparse : Sparse play blank D (i+1+j) P
  away : ∀ a ∈ D, ∀ h ≤ 9, (play a).site (i+1+h) ≠ w.site (i+1+h)
  waitAlias : ∀ a ∈ D, ∀ h, AliasSite ((play a).site (i+1+h)) (w.site (i+1+h)) → 10 ≤ h
  waitMark : ∀ a ∈ D, ∀ h v y, i+1+h ≠ cut → markAt (play a) w (i+1+h) v y →
    y < size v → 10 ≤ h+1+v

theorem nearEdge (p : leaves w i d) (early : i+1+d < 36) (hd : d < j) (small : j ≤ 8)
    (m : ∀ a ∈ D, markAt (play a) w i j (size j))
    (sp : Sparse play blank D (i+1+j) P) : Edge w D i j (i+1+d) P where
  short := by omega
  before := early
  fixed a ha b hb := FrameOf.siteUnique (m a ha).2.2 (m b hb).2.2
  sparse := sp
  away a ha _ lim := nearInactive p hd small (m a ha) (by omega)
  waitAlias a ha _ := noNearAlias p hd small (m a ha)
  waitMark a ha _ _ _ ne := nearLater p (by omega) small (m a ha)

theorem maskEdge (small : j ≤ 9) (m : ∀ a ∈ D, outerStart (play a) w i)
    (fix : ∀ a ∈ D, ∀ b ∈ D, (play a).site (i+1+j) = (play b).site (i+1+j))
    (sp : Sparse play blank D (i+1+j) P) : Edge w D i j 0 P where
  short := small
  before := by decide
  fixed := fix
  sparse := sp
  away a ha _ := outerInactive (m a ha)
  waitAlias a ha _ := outerAlias (m a ha)
  waitMark a ha _ _ _ _ := outerMarker (m a ha)

#print axioms nearEdge
#print axioms maskEdge
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
