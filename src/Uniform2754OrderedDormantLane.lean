import Uniform2754OrderedDormantTime
import Uniform2754OrderedSkipped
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

theorem Dormant.noImmediate (o : Dormant w D i cut fee)
    (first : i+1 ≤ s) (lag : s ≤ i+1+3) (step : s+4 ≤ 36)
    (mem : a'∈D) (rows : seenRows (play a') w g k' m (X k') (s::bs) (y::us))
    (avoid : skipped cut m (s::bs)) :
    backward g m X z (s::bs) (y::us) k' ≠ .a := by
  rw [seenRows] at rows
  have off : X k' s=.dark := by
    by_contra nz
    exact o.noRun first lag mem rows.1 (o.toll first (by omega) mem rows.1 nz)
  rw [backward,earlier,ops,off]
  cases eq : readRow g s k' (m s) y with
  | nil =>
    cases backward g m X z bs us k' <;> simp [view,Operation.advances]
    split <;> decide
  | cons u vs =>
    have seen : u∈readRow g s k' (m s) y := by rw [eq];exact List.mem_cons_self
    obtain ⟨time,hit⟩ := rows.2.1 u seen
    have late := o.noEarly first lag mem time (avoid.avoid step seen) hit
    simp [view,late,Operation.advances]
#print axioms Dormant.noImmediate
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
