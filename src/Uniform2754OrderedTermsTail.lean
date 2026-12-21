import Uniform2754OrderedTerms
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



open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional
open Continuing (tickets)





namespace Terms
variable {h : ℕ} (L : Terms n) {U : Fin n → Finset (Core k)}

def active (a : Fin n) (i s j : ℕ) (e : Option (Fin n) ≃ Fin (n+1)) :=
  L.extended a i s j (fun b => b=true) (fun _ => 1) e

def finished (a : Fin n) (i s j h b : ℕ) (e : Option (Fin n) ≃ Fin (n+1)) :=
  L.extended a i s j (portionAccept h b) (portionFee h b) e

theorem post (e : Option (Fin n) ≃ Fin (n+1))
    (one : (Fintype.piFinset (tickets U)).Nonempty)
    (a : Fin n) (free : Exposed k (p.val+1+g) (onCore k (U a)))
    (X : ℕ → Ticket) (stop : ∀ d ≤ g,pattern p.val d (len g d) (X d))
    (before : lag ≤ g) (lo : 26 ≤ p.val) (hi : p.val+1≤32) (short : lag≤3) (small : g≤8)
    (time : 4*B=p.val+1+lag)
    (closed : Closed (routeOf k) (U a) (p.val+1+g))
    (edge : ∀ d ≤ g,∀ y∈U a,markAt (routeOf k y) (Event.path k (X d)) p.val g (size g))
    (helpers : ∀ d ≤ g,lag ≤ d →
      L.readyExcept (Event.path k (X d)) (4*B) (g-lag) (d-lag) U a)
    {R : ℚ} (pay : (L.active a p.val (4*B) g e).priced (4*B) R) :
    stoppedBill (fun d => _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B U a g (lag+d) (X (lag+d))) (g-lag) ≤ R := by
  let D := L.retired a p.val (4*B) (g+1)
  refine postPrice e U one a free X stop before lo hi short small time
    (fun b => b.elim (fun v => v=true) D.accept) (fun b => b.elim (fun _ => 1) D.charge)
    rfl le_rfl ?_ ?_ closed edge ?_ pay
  · simp [D,retired]
  · simp [D,retired,markedFees]
  intro d hd le
  exact L.markedReady (helpers d hd le) p.val (g+1)

theorem shortEnd (e : Option (Fin n) ≃ Fin (n+1))
    (one : (Fintype.piFinset (tickets U)).Nonempty)
    (a : Fin n) (free : Exposed k (p.val+1+g) (onCore k (U a)))
    (stop : pattern p.val g (len g g) x)
    (lo : 26 ≤ p.val) (hi : 4*B≤32) (short : g+h ≤ 3) (time : 4*B=p.val+1+g+h)
    (help : L.readyExcept (Event.path k x) (4*B) 0 0 U a)
    (R : ℕ → ℚ) (nn : ∀ i ≤ h,0 ≤ R i)
    (pay : ∀ i ≤ h,(L.finished a p.val (4*B) g h i e).priced (4*B) (R i)) :
    _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B U a g g x ≤ portionTotal h R := by
  refine shortPrice e one a free stop lo hi short time R nn ?_
  intro i le _
  let D := L.retired a p.val (4*B) (g+1)
  exact ⟨fun b => b.elim (portionAccept h i) D.accept,fun b => b.elim (portionFee h i) D.charge,
    rfl,rfl,by simp [D,retired],by simp [D,retired,markedFees],
    L.markedReady help p.val (g+1),pay i le⟩
#print axioms post
#print axioms shortEnd
end Terms
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
