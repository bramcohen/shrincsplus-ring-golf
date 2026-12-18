import Uniform2754ChainRepairGapLoadCheck
import Uniform2754ChainRepairGapLoadBand
import Uniform2754ChainRepairGapBands
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired.Forest
variable {b : Fin 11} {i : Fin 63} {c : ℕ}

theorem viaLoads (lo : 29 ≤ n) (hi : n ≤ 73) (hj : 4*b.val+c < 26) (hc : c < 4)
    (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11)
    (V : Tier → ℚ) (nn : ∀ s,0 ≤ V s)
    (test : ∀ s,Tier.ok n s → Receipt n k hj w hw (b.val+1)
      (forecast n k (4*b.val+c) s) (V s))
    (Q : ℕ → Paired.Scalar)
    (desc : Single.PackedCheck n (Event.width k) b c
      (fun g r => V (grouping n c g r)) Q) :
    occurrenceCost (lengthEvent (4*b.val+c) i) k n ≤
      Load.unitCap k * Paired.starting (Event.width k) n false (Q 0) := by
  have hu : Width (Event.width k) := by unfold Width;fin_cases k <;> decide +kernel
  refine Single.finalPrice (V:=fun g r => V (grouping n c (Single.summary b.val g) r)) (by omega) hc (fun _ _ h => h.1.1.1) (fun _ _ => nn _)
    ?_ Q (desc.toWord hu)
  refine pairedPaid hj w hw hc lo hi _ ?_
  intro z s A M g g₀ d inner D a change
  obtain ⟨R,p,T,y,Y,np,check,keys,lg,pos,site,nv,bill⟩ :=
    test _ (attainable change.legal c D.card)
  let F := emptyRoster n k hj w hw
  obtain ⟨W,prices,le⟩ := reduced F (M:=partFee k g₀ b.val c D.card)
    (partFeeEnd _ _ _ _ _) lg pos site nv bill
  exact ⟨R,p,T,W,np,check,coveredBy _ keys,prices,le⟩
#print axioms viaLoads
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

