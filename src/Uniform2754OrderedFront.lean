import Uniform2754OrderedRateBook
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d : ℕ}




open Reentry.Uniform2754.HighSource.Rolling


open Colors CarrierPaid CarrierRolled CarrierAccept

namespace CensusSum

def front (n : ℕ) : Option (Fin n) ≃ Fin (n+1) where
  toFun := fun b => b.elim 0 Fin.succ
  invFun := Fin.cases (motive := fun _ => Option (Fin n)) none some
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro b; cases b using Fin.cases <;> rfl

def select (test : Bool → Prop) (fee : Lane → ℚ) (l : Lane) :=
  if test (decide (l=.centered)) then fee l else 0

def costTable (A : Book n s) := scaled (rolled A.step s)

theorem shift (L : Terms n) (a : Fin n) (j g s : ℕ)
    (test : Bool → Prop) (fee : Lane → ℚ) :
    let E := L.extended a j s g test fee (front n)
    let R := L.retired a j s (g+1)
    screen E.accept E.charge =
      Fin.cons (select test fee) (screen R.accept R.charge) := by
  funext i l
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero]; rfl
  | succ b => rw [Fin.cons_succ]; rfl

theorem extra (L : Terms n) (C : Book (n+1) s) (a : Fin n) (j g : ℕ)
    (test : Bool → Prop) (fee : Lane → ℚ) :
    C.rate (L.extended a j s g test fee (front n)) =
      let R := L.retired a j s (g+1)
      run n (screen R.accept R.charge) (advance (select test fee) (costTable C)) := by
  unfold Book.rate rolledCost
  rw [shift,run,Fin.cons_zero]
  simp only [Fin.cons_succ,costTable]

#print axioms extra
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
