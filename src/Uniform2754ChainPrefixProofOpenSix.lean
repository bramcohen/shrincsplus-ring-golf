import Uniform2754ChainPrefixProofOpenWeightedTrail
import Uniform2754ChainPrefixProofResidualSplit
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



open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.GapEdges
theorem impossibleSix {i : Fin 28} (lo : 3 ≤ i.val+1) (hi : i.val+1 ≤ 6)
    {p : Fin 44} (l : 32 ≤ p.val) (u : p.val < 34) (k : Fin 3) :
    Late.incomplete p k i = 0 := by
  have no (b : Bucket (i.val+1)) (x : Ticket) : ¬ partialAt p.val 11 k (i.val+1) b x := by
    intro e
    obtain ⟨g,hg,y,xs,ys,w,m,r⟩ := widthLate lo (by omega) l u e
    have a := (mem_Icc.mp hg).2
    exact Weighted.shortMinimum w (by omega) r hi m
  simp [Late.incomplete,u,occurrenceCost,avg,Masks.ind,no]

theorem throughSix {i : Fin 28} (lo : 3 ≤ i.val+1) (hi : i.val+1 ≤ 6) (k : Fin 3) :
    (∑ p ∈ activeDates, residual k i p) = 0 := by
  rw [smallCost k i (by omega),missingCost,impossibleSix (p:=32) lo hi (by decide) (by decide),
    impossibleSix (p:=33) lo hi (by decide) (by decide),zero_add]
#print axioms throughSix
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

