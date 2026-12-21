import Uniform2754OrderedDormantTicket
import Uniform2754OrderedDormantDirect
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

theorem Dormant.defer (o : Dormant w D i cut fee)
    (first : i+1 ≤ s) (dates : calendar s bs)
    (one : D.Nonempty) (rows : ∀ x∈D, seenRows (play x) w g k' m (X k') bs us)
    (last : ∀ x∈D,live (play x) w 36=true ↔ z k'=.centered)
    (plain : z k'=.none ∨ z k'=.b)
    (avoid : skipped cut m bs) (ok : compatible g m X z bs us)
    (old : reserved D i s fee (backward g m X z bs us k') P) :
    pending w D g m X z k' bs us P := by
  induction bs generalizing s us with
  | nil =>
    cases us with
    | nil =>
      rw [calendar] at dates
      subst s
      change reserved D i 36 fee (z k') P at old
      exact old.stop o plain
    | cons => simp [compatible] at ok
  | cons b bs ih =>
    cases us with
    | nil => simp [compatible] at ok
    | cons y us =>
      obtain ⟨eq,step,next⟩ := dates
      subst b
      rw [compatible] at ok
      by_cases off : X k' s=.dark
      · cases row : readRow g s k' (m s) y with
        | nil =>
          apply deferUse off row
          have cold : backward g m X z bs us k' ≠ .centered := by
            intro e
            have h := (ok.1 k').1.mpr e
            simp [ops,view,off,row,Operation.finishes] at h
          rw [backward,earlier,ops,off,row] at old
          exact ih (by omega) next (fun x hx => (rows x hx).2.2) avoid.tail ok.2
            (reserved.idle step cold old)
        | cons u vs =>
          exact o.startTicket first step next one rows last off row
            (avoid.avoid step (k':=k') (g:=g) (y:=y) (by rw [row];exact List.mem_cons_self)) old
      exact o.startDirect first step next one rows last off (ok.1 k') old
#print axioms Dormant.defer
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
