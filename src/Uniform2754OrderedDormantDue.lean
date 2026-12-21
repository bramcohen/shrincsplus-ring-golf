import Uniform2754OrderedDormantPrice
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

theorem Dormant.dueAt {ρ : Fin n → Lane → ℚ} {H : Fin n → Bool} {j : Tagged n} {cap : ℚ}
    (o : Dormant (goal B t) (restricted B g bs S j t k') i cut fee)
    (first : i+1 ≤ s) (lag : s ≤ i+1+3) (before : s < 36)
    (dates : calendar s bs) (ok : admittedForm bs g q f M H j)
    (one : (restricted B g bs S j t k').Nonempty) (cold : H k'=false)
    (avoid : skipped cut j.2.masks bs)
    (mass : ((restricted B g bs S j t k').card:ℚ) ≤ cap)
    (high : ∀ l, firstFee cap fee i s l ≤ ρ k' l) :
    due ρ g bs j (goal B t) (restricted B g bs S j t) k' := by
  obtain ⟨a,ha⟩ := one
  have start : taggedStart g bs j k' ≠ .centered := fun eq => by
    have := (ok.2.2.2 k').mp eq
    rw [cold] at this
    contradiction
  have off : k'∉j.1.live := by
    intro mem
    have e := (inRows ha).2.2.mpr mem
    rw [o.cold (by omega) le_rfl ha] at e
    contradiction
  have term (x) (hx : x∈restricted B g bs S j t k') :
      live (play x) (goal B t) 36=true ↔ terminalLane j.1.all j.1.live k'=.centered := by
    rw [(inRows hx).2.2,terminalLane,if_neg off]
    split <;> simp [off]
  have late : taggedStart g bs j k' ≠ .a :=
    o.initial first lag before dates ha (inRows ha).2.1 avoid
  have reserve := firstFee_reserved (fee:=fee) first before.le late start mass
  have p := o.defer first dates ⟨a,ha⟩ (fun x hx => (inRows hx).2.1) term
    (by unfold terminalLane;rw [if_neg off]; split <;> simp) avoid ok.2.2.1 reserve
  exact (p.finishAt dates ok.2.2.1 (by unfold terminalLane;split_ifs <;> decide)
    (by unfold terminalLane;split_ifs <;> decide)).mono (mul_le_mul_of_nonneg_right (high _) traceNN)
#print axioms Dormant.dueAt
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
