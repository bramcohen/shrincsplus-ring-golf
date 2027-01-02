import HeavyEarlyRun2752
import HeavyStreamSync2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

open Stream (Snapshot)
variable {r s : Row} {t : ℕ}

theorem same_target (h : Shared.Sync r s t) (x : State) (v : Move) :
    target r t x {} v = target s t x {} v := by
  rcases h.window with ⟨u,w⟩|⟨u,w,_⟩
  · simp [target,not_le.mpr u,not_le.mpr w,h.close]
  simp only [target,h.close,u,w,flag]

theorem same_item (h : Shared.Sync r s t) (g : Shared.Sync r s (t+1)) :
    item r t = item s t := by
  have col (k : ℕ) (m part : Marks) (w : ℕ) :
      column r t k m part w = column s t k m part w := by
    funext i c j
    simp only [column,cost,fees,charge,g.last.1,g.last.2]
  funext x
  simp only [item,h.reset,matrix,col]

theorem same_deliver (h : Shared.Sync r s t) (g : Shared.Sync r s (t+1)) :
    deliver r t = deliver s t := by
  funext b
  have act (i : ℕ) : moves r t b.1 i 1 = moves s t b.1 i 1 :=
    funext fun mode => h.move b.1 i 1 mode
  simp only [deliver,LoadFamily.uniformMoves,act,dest,same_target h,g.reset]

theorem same_pair (h : Shared.Sync r s t) (g : Shared.Sync r s (t+1))
    (cut : ℕ) (a : Snapshot) : pair r cut t a = pair s cut t a := by
  simp only [pair,advance,Stream.finish,parcels,batches,same_item h g,same_deliver h g,
    g.sameOutput,debt,Stream.grow,Shared.same_growth h,Shared.same_growth g,h.lanes]

#print axioms same_target
#print axioms same_item
#print axioms same_deliver
#print axioms same_pair
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
