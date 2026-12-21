import Uniform2754OrderedPortionMean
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


theorem portionPrice (e : Option (Fin n) ≃ Fin (n+1))
    (one : (Fintype.piFinset (tickets U)).Nonempty)
    (a : Fin n) (free : Exposed k (p.val+1+g) (onCore k (U a)))
    (lo : 26 ≤ p.val) (hi : 4*B≤32) (short : g+h ≤ 3) (time : 4*B=p.val+1+g+h)
    (le : i ≤ h) (part : (portion k x p g h i (onCore k (U a))).Nonempty)
    (accept : Option (Fin n) → Bool → Prop) (ρ : Option (Fin n) → Lane → ℚ)
    (liveFlag : accept none = portionAccept h i) (rate : ρ none = portionFee h i)
    (cold : accept (some a) = fun b => b=false)
    (fee : ρ (some a) = laneFee p.val (4*B) (g+1) 10)
    (helpers : ∀ j,j≠a → Grouped (Event.path k x) (4*B) 0 0
      (Event.path k) (tickets U j) (accept (some j)) (ρ (some j))) :
    PlainCertificate (Event.path k x) (4*B) (accept ∘ e.symm) (ρ ∘ e.symm)
      (pieceMean U x p g B h i a) := by
  obtain ⟨v,hv⟩ := one
  obtain ⟨y,hy⟩ := part
  have src : (Fintype.piFinset (_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.extra
      (portion k x p g h i (onCore k (U a))) (tickets U))).Nonempty := by
    refine ⟨fun j => j.elim y v,Fintype.mem_piFinset.mpr ?_⟩
    rintro (_|j)
    · exact hy
    exact Fintype.mem_piFinset.mp hv j
  refine plainGrouped (w:=Event.path k x) (s:=4*B) e (by omega)
    (ticketRoles k x p g a) _ src accept ρ ?_
  rintro (_|j)
  · rw [liveFlag,rate]
    have bill := portionSupply free (by omega) (by omega) le ⟨y,hy⟩
    rw [←time] at bill
    exact bill.grouped.plain
  by_cases eq : j=a
  · subst j
    rw [ticketRoles,if_pos rfl,cold,fee]
    exact (maskSupplied (G:=0) (d:=0) free ⟨v a,Fintype.mem_piFinset.mp hv a⟩ lo
      (by omega) (by omega) (by omega) (by omega)).grouped.plain
  rw [ticketRoles,if_neg eq]
  exact (helpers j eq).plain
#print axioms portionPrice
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
