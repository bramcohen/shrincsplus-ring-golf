import Uniform2754ChainPrefixProofReceipt
import Uniform2754ChainLateProofSwitch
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

theorem settle (r : ∀ p : Fin 44, 32 ≤ p.val → ∀ k (i : Fin 28), 3 ≤ i.val+1 →
    ∃ b c, ∃ a : Receipt p k i b c,
      a.price + Late.projected p k i + Late.incomplete p k i ≤ Late.Switch.ticks p k i) :
    Edge.late * 10^6 ≤ mixedTargets.late := by
  apply Late.Switch.fit
  intro p h k i hi
  obtain ⟨b,c,a,ok⟩ := r p h k i hi
  rw [Late.splitCell]
  exact le_trans (add_le_add (add_le_add (a.valid h) le_rfl) le_rfl) ok

#print axioms settle
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
