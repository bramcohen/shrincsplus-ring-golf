import Uniform2754OrderedAlternatePrice
import Uniform2754OrderedQuoted
import Uniform2754OrderedStoppedBill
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



theorem postPrice (e : Option (Fin n) ≃ Fin (n+1))
    (U : Fin n → Finset (Core k)) (one : (Fintype.piFinset (tickets U)).Nonempty)
    (i : Fin n) (free : Exposed k (p.val+1+g) (onCore k (U i)))
    (X : ℕ → Ticket) (stop : ∀ d ≤ g,pattern p.val d (len g d) (X d))
    (before : lag ≤ g) (lo : 26 ≤ p.val) (hi : p.val+1≤32) (short : lag≤3) (small : g≤8)
    (time : 4*B=p.val+1+lag)
    (accept : Option (Fin n) → Bool → Prop) (ρ : Option (Fin n) → Lane → ℚ)
    (hot : accept none = fun b => b=true) (credit : 1 ≤ ρ none .centered)
    (cold : accept (some i) = fun b => b=false)
    (fee : ρ (some i) = laneFee p.val (4*B) (g+1) 10)
    (closed : Closed (routeOf k) (U i) (p.val+1+g))
    (edge : ∀ d ≤ g,∀ y∈U i,markAt (routeOf k y) (Event.path k (X d)) p.val g (size g))
    (helpers : ∀ d ≤ g,lag ≤ d → ∀ j,j≠i →
      Grouped (Event.path k (X d)) (4*B) (g-lag) (d-lag)
        (Event.path k) (tickets U j) (accept (some j)) (ρ (some j)))
    {R : ℚ} (quoted : Quoted (4*B) (accept ∘ e.symm) (ρ ∘ e.symm) R) :
    stoppedBill (fun d => _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B U i g (lag+d) (X (lag+d))) (g-lag) ≤ R := by
  refine quoted.departures (e none) (G:=g-lag) (by omega) ?_ ?_ _ ?_
  · simp only [Function.comp_apply,Equiv.symm_apply_apply,hot]
    exact fun _ h => h
  · simpa only [Function.comp_apply,Equiv.symm_apply_apply] using credit
  intro d hd
  have bound : lag+d ≤ g := by omega
  obtain ⟨S,cert⟩ := alternatePrice e U one i free (stop _ bound) (by omega) bound
    lo hi short small time accept ρ (by rw [hot]) cold fee closed (edge _ bound)
    (helpers _ bound (by omega))
  rw [Nat.add_sub_cancel_left] at cert
  exact ⟨_,S,cert⟩
#print axioms postPrice
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
