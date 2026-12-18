import Uniform2754ChainPrefixProofSplice
import Uniform2754ChainPrefixProofIndexDocket
import Uniform2754ChainPrefixProofRaisedFinish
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


namespace Flexible

theorem roundedSpliceFinish {k : Fin 3} {i : Fin 28} (b : Fin 11) (hb : b.val < 8) (bits N : ℕ) (hn : i.val+1 ≤ N)
    {A : ℕ → Deck} {C : Switches} {P : Fin 44 → PartialPage}
    {W : Fin 44 → Index.Cache} {V : Index.Cache} {amount cap : ℕ}
    (a : ∀ j, j < 11 → Agrees (A j) N (Event.width k) j)
    (pages : ∀ p ∈ activeDates, Kernel.Sparse.Checks (P p)
      (readySheet p (blockAt p) (p.val%4) (Event.width k) (i.val+1)))
    (checks : ∀ p ∈ activeDates, Index.audit (Event.width k) (i.val+1) N (blockAt p)
      A C (W p) (allowRounded (i.val+1) (P p)) 0 ((blockAt p).val-8) = true)
    (batch : Index.audit (Event.width k) (i.val+1) N 8 A C V
      (meetIndex (Event.width k) (i.val+1) (allowRounded (i.val+1) ∘ P) W) 12 (8-b.val) = true)
    (root : Kernel.Sparse.opening (Event.width k) (i.val+1)
      (Roll.run (Event.width k) (i.val+1) N A C b.val 12 (Index.loadStep V b.val) b.val) = some amount)
    (cost : Late.scale k i * (Load.unitCap k * ((amount:ℚ) /
      ((Event.width k:ℚ)^(i.val+1) * Mixed.Packed.scale (Event.width k) 8 (i.val+1)
        (Ending.Invoice.denominator (i.val+1))))) ≤ cap) :
    (∑ p, Late.PooledRows.charge k i p) ≤ (cap:ℚ) + ∑ p ∈ activeDates, residual k i p := by
  let Z := raisedPolicy (Event.width k) (i.val+1) P
  have d : spliceDocket Z b (Event.width k) (i.val+1) N A C (allowRounded (i.val+1) ∘ P) W V amount :=
    ⟨fun p h => allowRoundedOK (i.val+1) (pages p h),checks,batch,root⟩
  refine (combinedCost Z bits k i C (fun p hp => roundedAt bits k i C p (P p) hp)).trans
    (add_le_add ?_ le_rfl)
  unfold combinedCharge
  dsimp only
  rw [spliceDocketOK Z b hb (bits:=bits) (widthOK k) hn a d]
  exact cost
#print axioms roundedSpliceFinish
end Flexible
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered


