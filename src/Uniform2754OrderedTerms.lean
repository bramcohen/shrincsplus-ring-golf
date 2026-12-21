import Uniform2754OrderedPostPrice
import Uniform2754OrderedShortPrice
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




structure Terms (n : ℕ) where
  accept : Fin n → Bool → Prop
  charge : Fin n → Lane → ℚ

namespace Terms
variable (L : Terms n)

def markedFees (a : Fin n) (i s j : ℕ) (b : Fin n) :=
  if b=a then laneFee i s j 10 else L.charge b

def retired (a : Fin n) (i s j : ℕ) : Terms n :=
  ⟨fun b => if b=a then fun v => v=false else L.accept b,L.markedFees a i s j⟩

def extended (a : Fin n) (i s j : ℕ) (test : Bool → Prop) (fee : Lane → ℚ)
    (e : Option (Fin n) ≃ Fin (n+1)) : Terms (n+1) :=
  let D := L.retired a i s (j+1)
  ⟨(fun b : Option (Fin n) => b.elim test D.accept) ∘ e.symm,
   (fun b : Option (Fin n) => b.elim fee D.charge) ∘ e.symm⟩

def priced (s : ℕ) (R : ℚ) := Quoted s L.accept L.charge R

def readyExcept (w : Contacts.Path) (s G d : ℕ) (U : Fin n → Finset (Core k)) (a : Fin n) :=
  ∀ b,b≠a → Grouped w s G d (Event.path k) (tickets U b) (L.accept b) (L.charge b)

theorem markedReady {U : Fin n → Finset (Core k)} {a : Fin n} {G : ℕ}
    (h : L.readyExcept w s G d U a) (i j : ℕ) :
    (L.retired a i s j).readyExcept w s G d U a := by
  intro b ne
  simpa only [retired,markedFees,if_neg ne] using h b ne

theorem prior {U : Fin n → Finset (Core k)} (one : (Fintype.piFinset (tickets U)).Nonempty)
    (a : Fin n) (stop : pattern p.val d (len g d) x)
    (gone : p.val+1+d < 4*B) (lt : d<g)
    (lo : 26 ≤ p.val) (hi : p.val+1≤32) (short : 4*B ≤ p.val+1+3) (small : g≤8)
    (closed : Closed (routeOf k) (U a) (p.val+1+g))
    (edge : ∀ y∈U a,markAt (routeOf k y) (Event.path k x) p.val g (size g))
    (help : L.readyExcept (Event.path k x) (4*B) 0 0 U a)
    {R : ℚ} (pay : (L.retired a p.val (4*B) g).priced (4*B) R) :
    _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B U a g d x ≤ R :=
  Quoted.plain pay a (retiredPrice U one a stop gone lt lo hi short small _ _
    (by simp [retired]) (by simp [retired,markedFees]) closed edge (L.markedReady help _ _))
#print axioms prior
end Terms
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
