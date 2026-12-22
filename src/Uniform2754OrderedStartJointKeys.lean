import Uniform2754OrderedStartKeys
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



theorem byJoint (U : Finset Seed) (S : Fin n → Finset Seed) (R : Finset (Fin n))
    (G : Tail s → Relative s R → ℚ) :
    (∑ u ∈ U, ∑ v ∈ Fintype.piFinset S,
      G (Density.key s u).2 (readKey s R (Density.key s u).1 v)) =
      inactive S R * ∑ a, ∑ r, jointCount s U S R a
        (fun i => (extendKey R r i).2) (fun i => (extendKey R r i).1) * G a r := by
  have per (z : Site) (a : Tail s) :
      (∑ u ∈ U.filter (fun u => Density.key s u = (z,a)),
        ∑ r, coefficient S R (Density.key s u).1 r * G (Density.key s u).2 r) =
        ((Density.fiber U (z,a)).card : ℚ) * ∑ r, coefficient S R z r * G a r := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro u hu
    rw [(mem_filter.mp hu).2]
  simp_rw [byRelative]
  rw [←mul_sum,←sum_fiberwise (s:=U) (g:=Density.key s),Fintype.sum_prod_type,sum_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  simp_rw [per,mul_sum,←mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [←sum_mul]
  rfl

#print axioms Seeds.byJoint
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
