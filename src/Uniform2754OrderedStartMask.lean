import Uniform2754OrderedStartTeams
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



open Wide.Repair.Hybrid Coins.Account.CarrierTapePaid

variable {bs : List ℕ} {g : ℕ} {K T : Finset (Fin n)} {v : DrawRanks n}
    {S : Fin n → Finset Seed} {t : Tape} {q f : ℕ} {R : Ranks (Fin n)}
    {M : Policies} {u : Archive n} {flags : Fin n → Bool}

open HighSource.Rolling Coins.Account.Colors Coins.Account.CarrierClose
open Coins.Account.CarrierSupply Coins.Account.CarrierRolled Coins.Account.CarrierAccept

def allowed (D : Finset Tape) (S : Fin n → Finset Seed) (t : Tape) (i : Fin n) :=
  if t ∈ D then S i else ∅

theorem maskMean (hn : 0 < n) (D : Finset Tape) (S : Fin n → Finset Seed)
    (I : Finset (Teams n)) (flags : Fin n → Bool) (bs : List ℕ) :
    wholeMean' (allowed D S) (fun z => Contacts.Masks.ind (allEvent I s B q f bs flags z)) =
      wholeMean S (fun z => Contacts.Masks.ind (rowEvent D I s B q f bs flags z)) := by
  unfold wholeMean' wholeMean
  apply congrArg avg
  funext v
  apply congrArg avg
  funext t
  by_cases h : t ∈ D
  · have eq : allowed D S t = S := funext fun _ => if_pos h
    rw [eq]
    simp only [rowEvent,allEvent,h,true_and]
  have eq : Fintype.piFinset (allowed D S t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have a := Fintype.mem_piFinset.mp hx ⟨0,hn⟩
    simp only [allowed,if_neg h,notMem_empty] at a
  simp [eq,rowEvent,h,Contacts.Masks.ind]

#print axioms Seeds.maskMean
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
