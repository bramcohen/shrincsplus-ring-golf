import Uniform2754OrderedFixedWindow
import Uniform2754OrderedEdgeBase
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

theorem actualNear (p : leaves w i d) (early : i+1+d < 36)
    (hd : d < j) (small : j ≤ 8) (hi : i+1+j ≤ 44) :
    Edge w (atMark w i j (size j)) i j (i+1+d) (2^46) := by
  refine nearEdge p early hd small ?_ (freeSource hi
    (fun _ ha _ hb => (pinned ha).trans (pinned hb).symm))
  intro a ha
  refine ⟨by have := size_pos j; omega,le_rfl,?_⟩
  change (Reentry.Partial.frame w i).atSite j ((play a).site (i+1+j)) (1024+size j)
  rw [pinned ha]
  exact atTarget ..

theorem actualMask (small : j ≤ 9) (hi : i+1+j ≤ 44)
    (start : ∀ a ∈ D, outerStart (play a) w i)
    (bits : ∀ a∈D,∀ b∈D,∀ l, i+1 ≤ l → l < i+1+j → bitAt a.2 l = bitAt b.2 l) :
    Edge w D i j 0 (2^(46-j)) := by
  have fix : ∀ a∈D,∀ b∈D,(play a).site (i+1) = (play b).site (i+1) :=
    fun a ha b hb => FrameOf.siteUnique (start a ha) (start b hb)
  refine maskEdge small start ?_ (fixedWindow hi fix bits)
  intro a ha b hb
  have same (e : ℕ) (le : e ≤ j) :
      motion a.2 a.1 (i+1+e) = motion b.2 b.1 (i+1+e) := by
    induction e with
    | zero => exact fix a ha b hb
    | succ e ih =>
      rw [←Nat.add_assoc,motion,motion,ih (by omega),bits a ha b hb (i+1+e) (by omega) (by omega)]
  exact same j le_rfl
#print axioms actualNear
#print axioms actualMask
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
