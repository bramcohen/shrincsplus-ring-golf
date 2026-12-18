import Uniform2754ChainRimTickets
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP




abbrev NOp := Tickets → Tickets
def Covers (q : ℕ) (A : Op) (B : NOp) :=
  ∀ a X Y, Pays q a X Y → Pays q (a+1) (A X) (B Y)

theorem ticketPush {q : ℕ} {r : ℕ → DuoCost} {v : ℕ → Ticket} (ok : ∀ n < q, (v n).held (r n)) :
    Covers q (op r) (push v) := fun _ _ _ h => payPush h ok

def many (M : NOp) (X : Tickets) : ℕ → Tickets
  | 0 => X
  | m+1 => M (many M X m)

theorem coverMany {q : ℕ} {M : ℕ → Op} {h : ℕ} {A : NOp} (hm : Covers q (M h) A)
    {X : Cube} {Y : Tickets} (p : Pays q 0 X Y) (m : ℕ) :
    Pays q m (stack M (List.replicate m h) X) (many A Y m) := by
  induction m with
  | zero => exact p
  | succ m ih =>
    rw [List.replicate_succ,stack,LinearMap.comp_apply,many]
    exact hm _ _ _ ih

def cook (R : Recipe) (V : ℕ → NOp) (x : Tickets) : ℕ → ℕ → ℕ → Tickets
  | 0,_,_ => x
  | n+1,h,k =>
    if k=0 then x else
    match R.quote h k with
    | .stop => x
    | .draw => ∑ v ∈ R.bands h, chargeN (roundUp 1 (min v k) k)
        (V v (cook R V x n h (k-v)))
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1),chargeN (roundUp m 1 m.factorial)
          (many (V h) (if k ≤ m*h then x else cook R V x n (R.down h) (k-m*h)) m)
      else x

theorem cookOk {q : ℕ} (R : Recipe) (V : ℕ → NOp)
    (hv : ∀ i,Covers q (R.take i) (V i)) {X : Cube} {Y : Tickets} (p : Pays q 0 X Y)
    (n h k : ℕ) : Pays q 0 (bake R X n h k) (cook R V Y n h k) := by
  induction n generalizing h k with
  | zero => exact p
  | succ n ih =>
    rw [bake,cook]
    by_cases z : k=0
    · simp only [if_pos z];exact p
    simp only [if_neg z]
    cases R.quote h k with
    | stop => exact p
    | draw =>
      apply paySum
      intro i _
      exact payRound (hv i 0 _ _ (ih h (k-i))) _ _ (Nat.pos_of_ne_zero z)
    | split c =>
      by_cases e : k ≤ c*h
      case neg => simp only [if_neg e]; exact p
      simp only [if_pos e]
      apply paySum
      intro m _
      by_cases a : k ≤ m*h
      · simp only [if_pos a]
        simpa only [Nat.cast_one] using payRound (coverMany (M:=R.take) (h:=h) (hv h) p m) 1 _ (Nat.factorial_pos m)
      simp only [if_neg a]
      simpa only [Nat.cast_one] using payRound (coverMany (M:=R.take) (h:=h) (hv h) (ih (R.down h) (k-m*h)) m) 1 _ (Nat.factorial_pos m)

