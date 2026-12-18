import Uniform2754ChainPrefixProofSparsePrice
import Uniform2754ChainPrefixProofRep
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


open Kernel.Sparse
theorem reindexMaster {u n a : ℕ} {A : Deck} (ha : a<11)
    (h : Agrees A n (repWidth u a) (repBlock a)) :
    Agrees A n u a := by
  intro e l he i o tag
  have eq := congrFun (congrFun (congrFun (congrFun (congrFun
    (groupedDeck n u a ha) e) l) i) o) tag.val
  rw [sourceOK n u a e l he i o tag,sourceOK _ _ _ e l he i o tag] at eq
  exact (h e l he i o tag).trans eq.symm

theorem finishDirect {k : Fin 3} {i : Fin 28} {bits : ℕ}
    {A : ℕ → Deck} {C : Switches} {H : Fin 44 → PartialPage}
    {W : Fin 44 → Cache} {V : Cache} {amount cap : ℕ}
    (a : ∀ j, j < 11 → Agrees (A j) (i.val+1) (Event.width k) j)
    (h : docket (Event.width k) (i.val+1) A C H W V amount)
    (cost : Late.scale k i * (Load.unitCap k * ((amount:ℚ) /
      ((Event.width k:ℚ)^(i.val+1) * Mixed.Packed.scale (Event.width k) 8 (i.val+1)
        (Ending.Invoice.denominator (i.val+1))))) ≤ cap) :
    combinedCharge bits k i C ≤ cap := by
  unfold combinedCharge
  dsimp only
  rw [docketOK (bits:=bits) (widthOK k) a h]
  exact cost
#print axioms reindexMaster
#print axioms finishDirect
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
