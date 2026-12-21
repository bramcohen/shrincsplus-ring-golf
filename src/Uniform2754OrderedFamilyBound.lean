import Uniform2754OrderedHelperFamily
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








variable {U : Fin n → Finset (Core k)} {a : Fin n} {D : Fin n → Choice}
    {V : Fin n → Ticket → ℕ → Finset (Core k)} {r : Fin n → ℕ}


theorem Family.ready (h : Family w j s k U a D V)
    (pre : Paired.Forest.Prefix (j+1) w (Event.path k x)) (hr : r∈choices D) :
    (Fintype.piFinset (tickets (blocks V x r))).Nonempty ∧
      ∀ G d,(fees D r).readyExcept (Event.path k x) s G d (blocks V x r) a := by
  constructor
  · obtain ⟨y,hy⟩ := h.source
    have entry (b : Fin n) : (population k (V b x (r b))).Nonempty := by
      by_cases eq : b=a
      · subst b
        rw [h.base hr,h.same]
        exact ⟨_,Fintype.mem_piFinset.mp hy a⟩
      exact (h.other b eq).full _ pre _ (Fintype.mem_piFinset.mp hr b)
    choose z hz using entry
    exact ⟨z,Fintype.mem_piFinset.mpr hz⟩
  intro G d b ne
  exact (h.other b ne).supply _ pre _ (Fintype.mem_piFinset.mp hr b) G d

def familyCost (D : Fin n → Choice) (bill : (Fin n → ℕ) → ℚ) :=
  ∑ r∈choices D,weights D r * bill r

theorem Family.bound (e : Option (Fin n) ≃ Fin (n+1))
    (z : Core k) (ranks : Ranks (Fin n)) (x : Ticket)
    (lo : 26 ≤ p.val) (hi : 4*B≤32) (short : lag≤3) (small : g≤8)
    (time : 4*B=p.val+1+lag)
    (closed : Closed (routeOf k) (U a) (p.val+1+g))
    (edge : ∀ y∈U a,markAt (routeOf k y) (routeOf k z) p.val g (size g))
    (h : Family (routeOf k z) p.val (4*B) k U a D V)
    (bill : (Fin n → ℕ) → ℚ)
    (fit : ∀ r∈choices D,(fees D r).Fits e a p.val (4*B) g lag (bill r)) :
    switched p B z ranks x U a g ≤ familyCost D bill :=
  mixBound e a z ranks x lo hi short small time closed edge (blocks V) (fees D) bill
    (fun _ => h.nonneg) (fun _ => h.covering) (fun _ pre _ => h.ready pre) fit
#print axioms Family.bound
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
