import Uniform2754OrderedStartFullKeys
import Uniform2754OrderedStartJointKeys
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (prior depth seenExposure bounded)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}


variable {n j : ℕ} {b : Bucket n} {x : Ticket} {vs : Fin n → Role}



def jointRate (k : Fin 3) (s j : ℕ) (P : Ticket → Prop) (H : Fin n → Ticket → Prop)
    (w : Contacts.Path) (xs : List (Cover.Mark (Fin n))) (R : Finset (Fin n)) : ℚ :=
  ((Seeds.mass s P * ∏ i ∈ R,
        Seeds.mass s (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i)) *
        (_root_.Uniform2754.OrderedStart.Pivot.base (s-(j+1)) ^ R.card *
        _root_.Uniform2754.OrderedStart.Pivot.factor (fun i => _root_.Uniform2754.OrderedStart.Pivot.excess (s-(j+1)) (_root_.Uniform2754.OrderedStart.Pivot.depth xs i)) R)) /
    (((2:ℚ)^s)^R.card * 2^s)

theorem compareRelative {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}
    {U : Finset Seed} {S : Fin n → Finset Seed} {H : Fin n → Ticket → Prop}
    (w : Contacts.Path) (e : Cover.Complete f p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ s) (hi : s ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (reprU : ∀ r ∈ U, represented k (j+1) s y P r)
    (reprS : ∀ i, ∀ r ∈ S i, represented k (j+1) s y
      (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i) r)
    (R : Finset (Fin n))
    (z : Tape → Site) (G : Tail s → Relative s R → ℚ) (nn : ∀ a r, 0 ≤ G a r) :
    (∑ u ∈ U, ∑ v ∈ Fintype.piFinset S,
      G (Density.key s u).2 (readKey s R (Density.key s u).1 v)) ≤
      jointRate k s j P H w xs R *
      ∑ t : Tape, ∑ v ∈ Fintype.piFinset (Density.expand S R),
        G (remaining s t) (readKey s R (z t) v) := by
  rw [byJoint,fullRelative hi,←mul_assoc (jointRate ..),mul_assoc (inactive S R),
    mul_left_comm (jointRate ..),jointRate,div_mul_cancel₀ _ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  exact mul_le_mul_of_nonneg_right
    (relativeCount w e hj lo hi target past reprU reprS R a _ _) (nn a r)

#print axioms Seeds.compareRelative
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
