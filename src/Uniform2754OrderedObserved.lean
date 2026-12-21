import Uniform2754OrderedNarrow
import Uniform2754OrderedOfferSplit
import Uniform2754OrderedStopInput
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

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered (len)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Stopping (trace)
variable {G d : ℕ}

def prefixRun (a w : Contacts.Path) (s G d : ℕ) :=
  ∀ b < min G (d+1), (Reentry.slot a w s b).live=true ↔ b < d

theorem seenRows.block (dates : calendar s bs) (rows : seenRows a w g i m Y bs us)
    (b : ℕ) (endAt : s+b < 36) : Models a w (s+4*(b/4)) (Y (s+4*(b/4))) := by
  induction bs generalizing s us b with
  | nil => rw [calendar] at dates;omega
  | cons j js ih =>
    cases us with
    | nil => simp [seenRows] at rows
    | cons u us =>
      obtain ⟨hj,_,rest⟩ := dates
      subst j
      rw [seenRows] at rows
      by_cases h : b < 4
      · rw [show s+4*(b/4) = s by omega]
        exact rows.1
      rw [show s+4*(b/4)=s+4+4*((b-4)/4) by omega]
      exact ih rest rows.2.2 (b-4) (by omega)

theorem observedMatch (dates : calendar s bs)
    (rows : seenRows a w g i m (X i) bs us)
    (run : prefixRun a w s G d) :
    matchesRun (follows X i s) G (36-s) d := by
  exact runMatch (fun b hb => rows.block dates b (by omega)) (fun b hb => run b (by omega))

theorem observedCross (run : prefixRun a w s G d)
    (before : s < 36) (cross : 36-s < G) (on : 36-s ≤ d) :
    live a w 36=true ∧ trace (G-(36-s)) (d-(36-s)) a w := by
  constructor
  · have h := (run (35-s) (by omega)).mpr (by omega)
    rw [Reentry.carry] at h
    unfold live Reentry.slot
    unfold Reentry.slot at h
    rwa [show s+(35-s+1)=36 by omega] at h
  intro b hb
  have h := run (36-s+b) (by unfold len at hb;omega)
  unfold Reentry.slot at h ⊢
  rw [←Nat.add_assoc,Nat.add_sub_of_le before.le] at h
  rw [h]
  omega
#print axioms observedCross
#print axioms observedMatch
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
