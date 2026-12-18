import Uniform2754ChainPrefixProofSliced
import Uniform2754ChainPrefixProofAssembled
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


def compactDirect (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44) :=
  Late.scale k i * (Load.unitCap k *
    computed p (blockAt p) (Event.width k) (i.val+1) bits C (Mixed.Ending.sliced (p.val%4)))

theorem directRewrite (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44)
    (hp : 32 ≤ p.val) :
    fastDirect 28 bits k i C p = compactDirect bits k i C p := by
  have hb : 8 ≤ (blockAt p).val := by simp only [blockAt];omega
  have hc : p.val%4 < 4 := by omega
  rw [fastDirect,←packedLibraryEq 28 hb hc,Mixed.Ending.slicedEq _ _ hb hc]
  rfl

def residual (k : Fin 3) (i : Fin 28) (p : Fin 44) :=
  (if Late.needsProjection p i then Late.profileBill p k i (jointBill k (i.val+1) p.val) else 0) +
  (if p.val < 34 then Late.incomplete p k i else 0)

def activeDates := (univ : Finset (Fin 44)).filter (fun p => 32 ≤ p.val)

theorem splitCost (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) :
    (∑ p, cost 28 bits k i C p) =
    (∑ p ∈ activeDates, compactDirect bits k i C p) + ∑ p ∈ activeDates, residual k i p := by
  rw [←sum_add_distrib,activeDates,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold cost residual
  split
  · rename_i hp
    rw [directRewrite _ _ _ _ _ hp,add_assoc]
  rfl

theorem pricedTogether (bits : ℕ) (C : Fin 3 → Fin 28 → Switches)
    (a r : Fin 3 → Fin 28 → ℕ)
    (ok : (∑ k, ∑ i, (a k i + r k i)) ≤ 870209284)
    (d : ∀ k (i : Fin 28), 3 ≤ i.val+1 →
      (∑ p ∈ activeDates, compactDirect bits k i (C k i) p) ≤ a k i)
    (f : ∀ k (i : Fin 28), 3 ≤ i.val+1 →
      (∑ p ∈ activeDates, residual k i p) ≤ r k i) :
    Edge.late * 10^6 ≤ batchedTargets.late := by
  apply Late.PooledRows.fit (fun k i => a k i+r k i) ok
  intro k i hi
  refine le_trans (sum_le_sum fun p _ => assembledChargeLe (N:=28) bits k i (C k i) p (by omega)) ?_
  rw [splitCost,Nat.cast_add]
  exact add_le_add (d _ _ hi) (f _ _ hi)

#print axioms pricedTogether
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
