import Uniform2754OrderedExitCredit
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

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Stopping
variable {G d : ℕ}




theorem markedNonneg (bs : List ℕ) (u : Archive n) : 0 ≤ markedRate bs u := by
  refine prod_nonneg fun j _ => div_nonneg (sum_nonneg fun y _ => ?_) (Nat.cast_nonneg _)
  unfold eventAt Contacts.Masks.ind
  split <;> norm_num

def chargeAt (bs : List ℕ) (j : Tagged n) (C : ℚ) :=
  (j.2.rate bs * C) * markedRate bs j.2

theorem chargeBound {ρ : Fin n → Lane → ℚ} {j : Tagged n} {H : Fin n → Bool}
    (dates : calendar s bs) (ok : admittedForm bs g q f M H j)
    {price F : ℚ} {r : ℕ} (paid : price / 2^r ≤ unitBill ρ g bs j F) :
    chargeAt bs j price / 2^r ≤ firstCost ρ (taggedStart g bs j) *
      (chainCost g bs (taggedRoute g bs j) * F) := by
  have eq := rateEqn (ρ:=ρ) (E:=fun _ _ => F) dates ok
  change chargeAt bs j (unitBill ρ g bs j F) = _ at eq
  refine le_trans ?_ eq.le
  unfold chargeAt
  rw [mul_div_right_comm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left paid ok.2.1) (markedNonneg ..)
#print axioms chargeBound
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
