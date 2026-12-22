import Uniform2754OrderedStartGuard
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



open Wide.Repair.Hybrid

theorem renewJoint {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}
    {D : Finset Tape} {S : Fin n → Finset Seed} {H : Fin n → Ticket → Prop}
    (w : Contacts.Path) (e : Cover.Complete f p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ s) (hi : s ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (reprU : ∀ r ∈ D, represented k (j+1) s y P (goalSeed (j+1) r))
    (reprS : ∀ i, ∀ r ∈ S i, represented k (j+1) s y
      (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i) r)
    (R : Finset (Fin n))


    (flags : Fin n → Bool) (g : Fin n → List Act) (T K : Finset (Fin n)) (v : DrawRanks n)
    {c : Fin n → Coins.Account} (hs : s ≤ 36) (prog : ∀ i, Coins.Account.program s (c i) (g i))
    (sub : T ⊆ R) (idle : ∀ i, i ∉ R → ∀ a ∈ g i, a = .idle) :
    (∑ t ∈ D, renewCount (j+1) (Account.restrict (goal (j+1) t) s
      (selected (j+1) s S R flags t) g) T K v t) ≤
      jointRate k s j P H w xs R *
      ∑ t ∈ tailsOf s D, renewCount (j+1)
        (Account.restrict (goal (j+1) t) s (selected (j+1) s (Density.expand S R) R flags t) g) T K v t := by
  have swap (A : Finset Tape) (V : Fin n → Finset Seed) :
      (∑ t ∈ A, renewCount (j+1) (Account.restrict (goal (j+1) t) s
        (selected (j+1) s V R flags t) g) T K v t) =
      avg (fun u => ∑ t ∈ A, ∑ x ∈ Fintype.piFinset V,
        if guarded (j+1) s R flags t x then Density.test s (j+1) g T K v t u x else 0) := by
    simp_rw [Density.renewEq,guardEq,sum_filter]
    unfold avg
    rw [←sum_div,sum_comm]
  rw [swap,swap,←Return.avgMultiple]
  apply avgMono
  intro u
  refine liftTails w e hj lo hi target past reprU reprS R
    (fun t x => if guarded (j+1) s R flags t x then Density.test s (j+1) g T K v t u x else 0) ?_ ?_
  · intro t x
    unfold Density.test Masks.ind
    split_ifs <;> norm_num
  intro t t' x x' ht hx
  have eq := Density.testRelative hs (B:=j+1) (by omega) prog T K R sub idle v u t t' x x'
    (congrFun ht) (fun i h => by
      have a := congrFun hx ⟨i,h⟩
      exact (Prod.mk.inj a))
  simp only [guardRelative hs R flags t t' x x' ht hx,eq]

#print axioms Seeds.renewJoint
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
