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

theorem Dormant.startDirect (o : Dormant w D i cut fee)
    (first : i+1 ≤ s) (step : s+4 ≤ 36) (dates : calendar (s+4) bs)
    (one : D.Nonempty) (rows : ∀ x∈D, seenRows (play x) w g k' m (X k') (s::bs) (y::us))
    (last : ∀ x∈D,live (play x) w 36=true ↔ z k'=.centered)
    (act : X k' s ≠ .dark)
    (ok : (ops g m X s y k').agrees (backward g m X z bs us k'))
    (old : reserved D i s fee (backward g m X z (s::bs) (y::us) k') P) :
    pending w D g m X z k' (s::bs) (y::us) P := by
  obtain ⟨a,ha⟩ := one
  have models (x) (hx : x∈D) : Models (play x) w s (X k' s) := (rows x hx).1
  have use := o.toll first (by omega) ha (models a ha) act
  have off := o.cold first (by omega) ha
  rw [live,(models a ha).2 0 (by decide)] at off
  rw [backward,earlier,ops] at old
  obtain ⟨L,lane,rfl⟩ := old.direct act off
  have valid := (models a ha).1
  have endAt : ((X k' s).atSlot 3).live=true ↔ backward g m X z bs us k'=.centered := by
    rw [←ok.1]
    simp only [ops,view,if_neg act,off,Bool.false_eq_true,if_false]
    cases e : ((X k' s).atSlot 3).live <;> simp [Operation.finishes]
  apply startRun (o.low L) valid act endAt
  refine seenRows.enter dates (o.direct step valid use lane models) ⟨a,ha⟩
    (fun x hx => (rows x hx).2.2) ?_ last
  intro x hx
  rw [doneHot,←(models x hx).2 3 (by decide),Reentry.carry]
  rfl
#print axioms Dormant.startDirect
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
