import Uniform2754OrderedBilled
import Uniform2754OrderedCenterEntry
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

variable {i : Fin n} {D : Finset Seed} {C : Account} {P : ℚ}
    {y : List (Record (Fin n))}


variable {a a' w' : Contacts.Path} {Y : ℕ → Run}

theorem seenRows.initial (dates : calendar s bs) (before : s < 36)
    (rows : seenRows a w g i m (X i) bs us) :
    backward g m X z bs us i=.centered ↔ live a w s=true := by
  cases bs with
  | nil => rw [calendar] at dates;omega
  | cons b bs =>
    cases us with
    | nil => simp [seenRows] at rows
    | cons y us =>
      obtain ⟨eq,_,_⟩ := dates
      subst b
      rw [seenRows] at rows
      rw [backward,earlier,ops,(stepLaws ..).1,(viewFits rows.1 rows.2.1).1]

theorem entered {j : Tagged n} {H : Fin n → Bool}
    (dates : calendar s bs) (before : s<36) (ok : admittedForm bs g q f M H j)
    (one : (restricted B g bs S j t i).Nonempty)
    (entry : ready (goal B t) s (restricted B g bs S j t i) C)
    (hot : C.hot=H i) :
    enters (goal B t) (restricted B g bs S j t i) s g j.2.masks j.2.tracks
      (terminalLane j.1.all j.1.live) i bs j.2.rows C := by
  refine seenRows.enter dates entry one (fun x hx => (inRows hx).2.1) ?_ ?_
  · intro x hx
    rw [hot]
    apply Bool.eq_iff_iff.mpr
    exact (ok.2.2.2 i).symm.trans ((inRows hx).2.1.initial dates before)
  intro x hx
  rw [(inRows hx).2.2,terminalLane]
  by_cases m : i ∈ j.1.live <;> simp [m]
  split <;> simp
#print axioms entered
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
