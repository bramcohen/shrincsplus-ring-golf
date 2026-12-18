import Uniform2754ChainPrefixProofPooledPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket)
local notation "creditS" => Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit


variable {b : Fin 11} {c : ℕ} {p : Fin 44} {m : Fin 9} {K : Type} [DecidableEq K]



open Reentry.Paired.Forest.Single
open Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse


open Mixed


open Mixed.Packed


open Mixed.Ending



open Mixed.Ending.Invoice (Cert)



open Mixed.Kernel


def needDates (i : Fin 28) := activeDates.filter (fun p => Late.needsProjection p i)

def adjustment (k : Fin 3) (i : Fin 28) :=
  ∑ p ∈ needDates i, Late.profileBill p k i (jointBill k (i.val+1) p.val)

def missingCost (k : Fin 3) (i : Fin 28) :=
  Late.incomplete 32 k i + Late.incomplete 33 k i

theorem splitResidual (k : Fin 3) (i : Fin 28) :
    (∑ p ∈ activeDates, residual k i p) = adjustment k i + missingCost k i := by
  have ht : activeDates.filter (fun p => p.val < 34) = {32,33} := by
    ext p
    simp only [activeDates,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    omega
  unfold residual adjustment missingCost needDates
  rw [sum_add_distrib,←sum_filter,←sum_filter,ht,sum_insert (by decide),sum_singleton]

theorem noSmall (i : Fin 28) (h : i.val+1 < 9) : needDates i = ∅ := by
  ext p
  rw [needDates,Finset.mem_filter]
  simp only [Late.needsProjection,notMem_empty,iff_false]
  split_ifs <;> omega

theorem smallCost (k : Fin 3) (i : Fin 28) (h : i.val+1 < 9) :
    (∑ p ∈ activeDates, residual k i p) = missingCost k i := by
  rw [splitResidual,adjustment,noSmall i h,sum_empty,zero_add]

def casesByLoad (n : ℕ) : Finset (Fin 44) :=
  if n < 9 then ∅ else if n=9 then {35} else if n=10 then {32,33,34,35}
  else {32,33,34,35,36,37,38,39}

theorem casesExact (i : Fin 28) : needDates i = casesByLoad (i.val+1) := by
  ext p
  rw [needDates,Finset.mem_filter,activeDates,Finset.mem_filter]
  simp only [mem_univ,true_and,Late.needsProjection,casesByLoad]
  split_ifs <;> simp <;> omega

#print axioms smallCost
#print axioms casesExact
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
