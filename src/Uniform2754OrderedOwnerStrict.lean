import Uniform2754OrderedOwnerNear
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



open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered (tracked away deferred beforeTurn)
variable {a : Contacts.Path} {h v d : ℕ}


theorem strictCone {b y : ℤ} (r : Geometry.reaches b v y)
    (lo : size h < b) (hi : b < 2*size h) :
    ∃ z, size (h+v) < z ∧ z < 2*size (h+v) ∧ Geometry.same z y := by
  obtain ⟨u,p,q,c⟩ := r
  have a := Int.mul_lt_mul_of_pos_left lo (size_pos v)
  have b' := Int.mul_le_mul_of_nonneg_left (show b+1 ≤ 2*size h by omega) (show 0 ≤ size v by omega)
  rw [Int.mul_add,Int.mul_left_comm] at b'
  rw [size_add,Int.mul_comm]
  exact ⟨_,by omega,by omega,c⟩

theorem nearLater (p : leaves w i d) (ne : h ≠ d) (small : j ≤ 8)
    (m : markAt a w i j (size j))
    (next : markAt a w (i+1+h) v ξ) (lt : ξ < size v) :
    10 ≤ h+1+v := by
  obtain ⟨b,r,c⟩ := markerParent next.2.2 next.1 lt
  obtain ⟨s,l,u,b0⟩ := lowerSibling p ne
  let frame0 := Reentry.Partial.frame w i
  have reach := FrameOf.reachFrom b0 (orientReach frame0.reverse frame0.site.val (h+1) r)
  obtain ⟨z,lo,hi,e⟩ := strictCone reach l u
  change AliasSite (a.site (i+1+h+1+v)) b at c
  rw [show i+1+h+1+v=i+1+(h+1+v) by omega] at c
  change Geometry.same z (Geometry.orient (Reentry.Partial.frame w i).reverse (↑frame0.site.val) (↑b.val) (h+1+v)) at e
  have inh : ∃ y, size (h+1+v) < y ∧ y ≤ 2*size (h+1+v) ∧
      (Reentry.Partial.frame w i).atSite (h+1+v) (a.site (i+1+(h+1+v))) (1024+y) := by
    cases b1 : (Reentry.Partial.frame w i).reverse <;> rcases c with c|c
    all_goals
      simp only [FrameOf.atSite,Geometry.orient,b1,Bool.false_eq_true,↓reduceIte,Geometry.same,frame0] at e c ⊢
      first | exact ⟨z,lo,hi.le,by omega⟩ | exact ⟨z+1,by omega,by omega,by omega⟩
  obtain ⟨y,l',u',b'⟩ := inh
  have compat := Reentry.Partial.coexist (a:=a) (i:=i+1) m.2.2 b'
  rcases laterMarker small m.1 m.2.1 l'.le u' compat with ⟨_,_,eq⟩|⟨lo,edge⟩
  · exact False.elim (l'.ne eq.symm)
  have pos := size_pos j
  by_contra! bad
  have := edge (by omega)
  omega
#print axioms nearLater
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
