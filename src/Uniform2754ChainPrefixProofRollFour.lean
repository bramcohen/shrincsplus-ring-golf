import Uniform2754ChainFootprintRollTest
import Uniform2754ChainPrefixProofRollFinish
import Uniform2754ChainPrefixProofDeckB4N6Ready
import Uniform2754ChainPrefixProofDeckB5N6Ready
import Uniform2754ChainPrefixProofSimple4U16Price
import Uniform2754ChainPrefixProofSimple4U16Join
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
private theorem auditLast {u n N : ℕ} {A : ℕ → Deck} {C : Switches} {F : Index.Cache}
    {P : PartialPage} (h : Index.ticket u n N A C F P 12 7 = true) :
    Index.audit u n N 8 A C F P 12 1 = true := by
  rw [Index.audit,Bool.and_eq_true]
  exact ⟨rfl,h⟩

private theorem startCached {u n N : ℕ} {A : ℕ → Deck} {C : Switches} {F : Index.Cache}
    {b : Index.Block} {r : ℕ} (e : F 7 = b)
    (h : Kernel.Sparse.opening u n (Roll.run u n N A C 7 12 (Index.readRows b) 7) = some r) :
    Kernel.Sparse.opening u n (Roll.run u n N A C 7 12 (Index.loadStep F 7) 7) = some r := by
  rw [Index.loadStep,e]
  exact h

theorem totalRoll4U16 (bits : ℕ)
    :
    (∑ p, Late.PooledRows.charge 0 3 p) ≤ 745299 := by
  have h := Flexible.roundedRollFinish (k:=0) (i:=3) bits 6 (by decide)
    (A:=Index.Simple4U16.useDeck) (C:=Index.Simple4U16.cut) (P:=Index.Simple4U16.terminals)
    (W:=Index.Simple4U16.tails) (V:=Index.Simple4U16.main) (amount:=Index.Simple4U16.result) (cap:=745299)
    (Index.Simple4U16.useDeckOK Block4N6.checked Block5N6.checked) (Index.End4.terminalPrices 16 Block5N6.checked)
    Index.Simple4U16.endingReplay (auditLast Index.Simple4U16.pass7)
    (startCached (F:=Index.Simple4U16.main) (b:=Index.Simple4U16.v7) rfl Index.Simple4U16.roll4)
    (by simpa using priceSimple4U16)
  rw [throughSix (i:=3) (by decide) (by decide),add_zero] at h
  exact_mod_cast h
#print axioms totalRoll4U16
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
