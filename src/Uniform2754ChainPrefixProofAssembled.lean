import Uniform2754ChainPrefixProofMixOffer
import Uniform2754ChainPrefixProofPacketPrice
import Uniform2754ChainPrefixProofShortLibrary
import Uniform2754ChainLateProofDominance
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

def fastDirect (N bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44) :=
  Late.scale k i * (Load.unitCap k *
    computed p (blockAt p) (Event.width k) (i.val+1) bits C (packedLibrary N (p.val%4)))

theorem fastDirectEq (N bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches)
    (p : Fin 44) (hp : 32 ≤ p.val) :
    upperPrice N k i (Kernel.choices C) p = fastDirect N bits k i C p := by
  have hb : 8 ≤ (blockAt p).val := by simp only [blockAt];omega
  rw [upperPrice,packedLibraryEq N hb (by omega : p.val%4<4),
    computedEq _ _ _ _ bits _ _ (widthOK k)]
  rfl

def cost (N bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44) :=
  if 32 ≤ p.val then
    fastDirect N bits k i C p +
    (if Late.needsProjection p i then Late.profileBill p k i (jointBill k (i.val+1) p.val) else 0) +
    (if p.val < 34 then Late.incomplete p k i else 0)
  else 0

theorem assembledChargeLe {N : ℕ} (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches)
    (p : Fin 44) (hn : i.val+1 ≤ N) :
    Late.PooledRows.charge k i p ≤ cost N bits k i C p := by
  unfold Late.PooledRows.charge cost
  split
  · rename_i h
    apply (Late.jointCell p k i h).trans
    rw [←fastDirectEq _ _ _ _ _ _ h]
    exact add_le_add (add_le_add (byDate hn _ h) le_rfl) le_rfl
  exact le_rfl

theorem combinedMixed (bits : ℕ) (C : Fin 3 → Fin 28 → Switches)
    (paid : ∀ k (i : Fin 28), 3 ≤ i.val+1 →
      (∑ p, cost 28 bits k i (C k i) p) ≤ Late.PooledRows.mixOffer k i) :
    Edge.late * 10^6 ≤ batchedTargets.late := by
  apply Late.PooledRows.withinMixed
  intro k i hi
  refine le_trans ?_ (paid k i hi)
  exact sum_le_sum fun p _ => assembledChargeLe bits k i _ p (by omega)

#print axioms combinedMixed
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
