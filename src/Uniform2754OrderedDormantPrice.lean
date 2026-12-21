import Uniform2754OrderedDormantDefer
import Uniform2754OrderedDormantLane
import Uniform2754OrderedBilled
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

def firstFee (cap : ℚ) (fee : ℕ → ℚ) (i s : ℕ) (l : Lane) :=
  if l=.none then cap else if l=.centered ∨ l=.a then 0 else fee (earliest s l - (i+1))

theorem firstFee_reserved {cap : ℚ} (before : i+1 ≤ s) (limit : s ≤ 36)
    (late : l ≠ .a) (cold : l ≠ .centered) (card : (D.card:ℚ) ≤ cap) :
    reserved D i s fee l (firstFee cap fee i s l) := by
  constructor
  · rintro rfl
    simpa [firstFee] using card
  intro nz
  refine ⟨earliest s l-(i+1),?_,by simp [firstFee,nz,cold,late]⟩
  have low : s ≤ earliest s l := by
    cases l <;> simp [earliest]; split <;> omega
  omega

theorem Dormant.initial (o : Dormant w D i cut fee)
    (first : i+1 ≤ s) (lag : s ≤ i+1+3) (before : s < 36)
    (dates : calendar s bs) (mem : a'∈D)
    (rows : seenRows (play a') w g k' m (X k') bs us)
    (avoid : skipped cut m bs) :
    backward g m X z bs us k' ≠ .a := by
  cases bs with
  | nil => rw [calendar] at dates;omega
  | cons b bs =>
    cases us with
    | nil => simp [seenRows] at rows
    | cons y us =>
      obtain ⟨eq,step,_⟩ := dates
      subst b
      exact o.noImmediate first lag step mem rows avoid

#print axioms firstFee_reserved
#print axioms Dormant.initial
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
