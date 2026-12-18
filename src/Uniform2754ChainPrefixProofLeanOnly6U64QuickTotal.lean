import Uniform2754ChainPrefixProofSpliceFinish
import Uniform2754ChainPrefixProofDeckB4N6Ready
import Uniform2754ChainPrefixProofDeckB5N6Ready
import Uniform2754ChainPrefixProofLeanOnly6U64Price
import Uniform2754ChainPrefixProofLeanOnly6U64QuickJoin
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
theorem conditionalLeanOnly6U64 (bits : ℕ)
    (h4 : Agrees Block4N6.table 6 16 2)
    (h5 : Agrees Block5N6.table 6 16 8) :
    (∑ p, Late.PooledRows.charge 2 5 p) ≤ 109062 := by
  have h := Flexible.roundedSpliceFinish (k:=2) (i:=5) 7 (by decide) bits 6 (by decide)
    (A:=Index.LeanOnly6U64.useDeck) (C:=Index.LeanOnly6U64.cut) (P:=Index.LeanOnly6U64.terminals)
    (W:=Index.LeanOnly6U64.tails) (V:=Index.LeanOnly6U64.main) (amount:=Index.LeanOnly6U64.result) (cap:=109062)
    (Index.LeanOnly6U64.useDeckOK h4 h5) (Index.End6.terminalPrices 64 h5)
    Index.LeanOnly6U64.endingReplay (by
      rw [show 8-(7:Fin 11).val=1 by decide,Index.audit,Bool.and_eq_true]
      exact ⟨rfl,Index.LeanOnly6U64.pass7⟩)
    (by
      rw [Index.loadStep,show Index.LeanOnly6U64.main (7 : Fin 11).val = Index.LeanOnly6U64.v7 by rfl]
      exact Index.LeanOnly6U64.fromSeven)
    (by simpa using priceLeanOnly6U64)
  rw [throughSix (i:=5) (by decide) (by decide),add_zero] at h
  exact_mod_cast h
theorem totalLeanOnly6U64 (bits : ℕ) :
    (∑ p, Late.PooledRows.charge 2 5 p) ≤ 109062 :=
  conditionalLeanOnly6U64 bits Block4N6.checked Block5N6.checked
#print axioms totalLeanOnly6U64
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
