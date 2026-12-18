import Uniform2754ChainPrefixProofQuickAudit
import Uniform2754ChainPrefixProofSpliceFinish
import Uniform2754ChainPrefixProofDeckB4N6Ready
import Uniform2754ChainPrefixProofDeckB5N6Ready
import Uniform2754ChainPrefixProofLeanOnly6U16Price
import Uniform2754ChainPrefixProofLeanOnly6U16QuickJoin
import Uniform2754ChainPrefixProofOpenSix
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
set_option exponentiation.threshold 500000
set_option maxHeartbeats 12000000
theorem viaRollSix (bits : ℕ)
    (h4 : Agrees Block4N6.table 6 16 2)
    (h5 : Agrees Block5N6.table 6 16 8) :
    (∑ p, Late.PooledRows.charge 0 5 p) ≤ 8189112 := by
  have h := Flexible.roundedSpliceFinish (k:=0) (i:=5) 7 (by decide) bits 6 (by decide)
    (A:=Index.LeanOnly6U16.useDeck) (C:=Index.LeanOnly6U16.cut) (P:=Index.LeanOnly6U16.terminals)
    (W:=Index.LeanOnly6U16.tails) (V:=Index.LeanOnly6U16.main) (amount:=Index.LeanOnly6U16.result) (cap:=8189112)
    (Index.LeanOnly6U16.useDeckOK h4 h5) (Index.End6.terminalPrices 16 h5)
    Index.LeanOnly6U16.endingReplay (by
      rw [show 8-(7:Fin 11).val=1 by decide,Index.audit,Bool.and_eq_true]
      exact ⟨rfl,Index.LeanOnly6U16.pass7⟩)
    (by
      rw [Index.loadStep,show Index.LeanOnly6U16.main (7 : Fin 11).val = Index.LeanOnly6U16.v7 by rfl]
      exact Index.LeanOnly6U16.fromSix)
    (by simpa using priceLeanOnly6U16)
  rw [throughSix (i:=5) (by decide) (by decide),add_zero] at h
  exact_mod_cast h
theorem totalRollSix (bits : ℕ) :
    (∑ p, Late.PooledRows.charge 0 5 p) ≤ 8189112 :=
  viaRollSix bits Block4N6.checked Block5N6.checked
#print axioms totalRollSix
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
