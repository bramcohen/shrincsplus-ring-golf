import Uniform2754OrderedHistoryEntry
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


theorem ordinarySeed {j : Tagged n} {H : Fin n → Bool} {ρ : Fin n → Lane → ℚ}
    (dates : calendar s bs) (before : s<36) (ok : admittedForm bs g q f M H j)
    (one : (restricted B g bs S j t i).Nonempty)
    (entry : ready (goal B t) s (S i) C)
    (hot : C.hot=H i) (cap : ∀ l,reserve (S i).card C s l ≤ ρ i l) :
    due ρ g bs j (goal B t) (restricted B g bs S j t) i := by
  have sub : restricted B g bs S j t i ⊆ S i := filter_subset _ _
  have a := entered dates before ok one
    (C:=C) (fun U hu => entry U (hu.trans sub)) hot
  apply entryDue dates ok a
  refine le_trans ?_ (cap _)
  unfold reserve
  split
  · simp only [settle,Bool.false_eq_true,if_false]
    split
    · exact Nat.cast_le.mpr (card_le_card sub)
    exact le_rfl
  exact le_rfl

theorem freshSeed {j : Tagged n} {H : Fin n → Bool} {ρ : Fin n → Lane → ℚ}
    (dates : calendar s bs) (before : s<36) (ok : admittedForm bs g q f M H j)
    (one : (restricted B g bs S j t i).Nonempty)
    (cold : H i=false)
    (unused : ((S i).card:ℚ) ≤ ρ i .none) (used : ∀ l,l≠.none → 2^46 ≤ ρ i l) :
    due ρ g bs j (goal B t) (restricted B g bs S j t) i := by
  apply ordinarySeed (C:=.ordinary .fresh) dates before ok one (fun _ _ => trivial) cold.symm
  intro l
  by_cases n : l=.none
  · subst l
    simpa [reserve,settle] using unused
  rw [reserve,if_neg n,price]
  split
  next h => exact False.elim (Account.due h)
  exact used l n
#print axioms ordinarySeed
#print axioms freshSeed
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
