import Uniform2754OrderedDormantTime
import Uniform2754OrderedDormantFee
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

variable {fee : ℕ → ℚ} {l : Lane} {k' : Fin n} {y : List (Record (Fin n))}
    {vs : List Visit} {a' : Seed}

variable {C : Account}

theorem Dormant.startTicket (o : Dormant w D i cut fee)
    (first : i+1 ≤ s) (step : s+4 ≤ 36) (dates : calendar (s+4) bs)
    (one : D.Nonempty) (rows : ∀ x∈D, seenRows (play x) w g k' m (X k') (s::bs) (y::us))
    (last : ∀ x∈D,live (play x) w 36=true ↔ z k'=.centered)
    (off : X k' s = .dark) (row : readRow g s k' (m s) y=visit::vs)
    (avoid : visit.date ≠ cut)
    (old : reserved D i s fee (backward g m X z (s::bs) (y::us) k') P) :
    pending w D g m X z k' (s::bs) (y::us) P := by
  have mark (x) (hx : x∈D) :=
    (rows x hx).2.1 visit (by rw [row];exact List.mem_cons_self)
  obtain ⟨a,ha⟩ := one
  have time := (mark a ha).1
  rw [backward,earlier,ops,off,row] at old
  obtain ⟨L,lane,rfl⟩ := old.ticket time
  apply startMark (o.low L) off row time
  have readyAt := o.ticket time (by unfold Visit.date;omega) avoid lane (fun x hx => (mark x hx).2)
  refine seenRows.enter dates readyAt ⟨a,ha⟩ (fun x hx => (rows x hx).2.2) ?_ last
  exact fun x hx => (o.cold (by omega) step hx).symm
#print axioms Dormant.startTicket
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
