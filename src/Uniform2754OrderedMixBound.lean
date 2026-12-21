import Uniform2754OrderedCovering
import Uniform2754OrderedSequenceBound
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
    {R : Ranks (Fin n)} {M : Policies}
    {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Reentry.Uniform2754.HighSource
variable {p : Fin 44} {x : Ticket} {d : ℕ} {H : Ticket → Prop}



variable {h : ℕ}




open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional (continuation)
open Continuing (tickets)
variable {U : Fin n → Finset (Core k)}


variable {J : Type} {K : Finset J} {V : J → Fin n → Finset (Core k)}
    {weight : J → ℚ} {a : Fin n}


open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional (stoppedBill switched forcePrefix)

theorem mixBound (e : Option (Fin n) ≃ Fin (n+1)) (a : Fin n)
    (z : Core k) (ranks : Ranks (Fin n)) (x : Ticket)
    (lo : 26 ≤ p.val) (hi : 4*B≤32) (short : lag≤3) (small : g≤8)
    (time : 4*B=p.val+1+lag)
    (closed : Closed (routeOf k) (U a) (p.val+1+g))
    (edge : ∀ y∈U a,markAt (routeOf k y) (routeOf k z) p.val g (size g))
    (W : Ticket → J → Fin n → Finset (Core k)) (L : J → Terms n) (bill : J → ℚ)
    (nn : ∀ j∈K,0 ≤ weight j)
    (splitAll : ∀ y : Ticket,Paired.Forest.Prefix (p.val+1) (routeOf k z) (Event.path k y) →
      Covering U a K (W y) weight)
    (parts : ∀ y : Ticket,Paired.Forest.Prefix (p.val+1) (routeOf k z) (Event.path k y) →
      ∀ j∈K,(Fintype.piFinset (tickets (W y j))).Nonempty ∧
        ∀ G d,(L j).readyExcept (Event.path k y) (4*B) G d (W y j) a)
    (fit : ∀ j∈K,(L j).Fits e a p.val (4*B) g lag (bill j)) :
    switched p B z ranks x U a g ≤ ∑ j∈K,weight j * bill j := by
  unfold switched
  refine le_trans (avgMono ?_) (le_of_eq (avgConst _))
  intro r
  let X := fun d => Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.force p.val d (len g d)
    (Stopping.Patched.target p.val B z ranks.2 x r)
  have pre (d) : Paired.Forest.Prefix (p.val+1) (routeOf k z) (Event.path k (X d)) :=
    forcePrefix p.val B ranks.2 z x r d (len g d) (by unfold len;omega)
  have stop (d) (_ : d ≤ g) : pattern p.val d (len g d) (X d) :=
    Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.forced _ _ _ _ (by unfold len;omega)
  let cost := fun j d => _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B (W (X d) j) a g d (X d)
  refine le_trans (b:=∑ d∈range (g+1),(∑ j∈K,weight j * cost j d) / 2^len g d) ?_ ?_
  · exact sum_le_sum fun d _ => div_le_div_of_nonneg_right
      ((splitAll _ (pre d)).alternate (g:=g) (B:=B) (x:=X d) (p:=p) (d:=d)) (by positivity)
  simp only [sum_div,mul_div_assoc]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (nn j hj)
  refine (L j).sequenceBound (p:=p) (lag:=lag) (B:=B) (g:=g) e a X
    (fun d => W (X d) j) stop (fun d _ => (parts _ (pre d) j hj).1)
    lo hi short small time ?_ ?_ (fun d _ => (parts _ (pre d) j hj).2) (fit j hj)
  · intro d _
    rw [(splitAll _ (pre d)).fixed j hj]
    exact closed
  intro d _
  rw [(splitAll _ (pre d)).fixed j hj]
  intro y hy
  have mark := edge y hy
  unfold markAt Reentry.Partial.frame Sibling at mark ⊢
  rw [(pre d).1 p.val (by omega),(pre d).2 p.val (by omega)] at mark
  exact mark
#print axioms mixBound
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
