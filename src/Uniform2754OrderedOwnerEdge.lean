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



variable {a : Contacts.Path} {h v : ℕ}

def outerStart (a w : Contacts.Path) (i : ℕ) :=
  (Reentry.Partial.frame w i).atSite 0 (a.site (i+1)) 0

theorem outerLow (base : outerStart a w i) (h : ℕ) :
    ∃ z : ℤ, 0 ≤ z ∧ z < size h ∧
      (Reentry.Partial.frame w i).atSite h (a.site (i+1+h)) z := by
  have m := FrameOf.advanceSite (p:=unitTape a) (a:=()) (t:=i+1) base h
  rw [Nat.zero_add] at m
  obtain ⟨z,l,u,e⟩ := m
  rw [Int.mul_zero,zero_add] at e
  exact ⟨z,l,u,Eq.symm e⟩

theorem outerInactive (base : outerStart a w i) (short : h ≤ 9) :
    a.site (i+1+h) ≠ w.site (i+1+h) := by
  intro eq
  obtain ⟨z,l,u,e⟩ := outerLow base h
  obtain ⟨y,lo,hi,hit⟩ := positionCone w i h
  have small := size_mono short
  change size h ≤ 512 at small
  rw [eq] at e
  exact different (by omega) (by omega) (e.symm.trans hit)

theorem outerWait (base : outerStart a w i) (lo : size h ≤ ξ) (hi : ξ ≤ 2*size h)
    (hit : (Reentry.Partial.frame w i).atSite h (a.site (i+1+h)) (1024+ξ)) : 10 ≤ h := by
  by_contra! bad
  have small := size_mono (show h ≤ 9 by omega)
  change size h ≤ 512 at small
  obtain ⟨z,l,u,e⟩ := outerLow base h
  exact different (by omega) (by omega) (e.symm.trans hit)

theorem outerAlias (base : outerStart a w i)
    (hit : AliasSite (a.site (i+1+h)) (w.site (i+1+h))) : 10 ≤ h := by
  obtain ⟨_,l,u,e⟩ := alternateCone hit
  exact outerWait base l u e

theorem outerMarker (base : outerStart a w i)
    (hit : markAt a w (i+1+h) v ξ) (lt : ξ < size v) : 10 ≤ h+1+v := by
  obtain ⟨_,l,u,e⟩ := nestedCone hit lt
  exact outerWait base l u e
#print axioms outerMarker
#print axioms outerAlias
#print axioms outerInactive
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
