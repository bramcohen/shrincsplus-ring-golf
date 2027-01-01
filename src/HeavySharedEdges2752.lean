import HeavySharedTime2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Shared

namespace Sync
variable {r s : Row} {t : ℕ} (h : Sync r s t)
include h

theorem send (p : Price) (x : State) (m : Marks) :
    emit p r t x m = emit p s t x m := by
  funext v
  rcases h.window with ⟨u,w⟩|⟨u,w,_⟩
  · simp [emit,not_le.mpr u,not_le.mpr w,h.last.1,h.last.2]
  simp only [emit,h.last.1,h.last.2,u,w,flag]

theorem edgeList (p : Price) : edges p r t = edges p s t := by
  funext x
  simp only [edges,h.reset,h.last.1,h.last.2,h.move,h.send]

theorem close : closing r t = closing s t := by
  simp only [closing,h.last.1,h.last.2]

theorem sameParcel : parcel r t = parcel s t := by
  funext x
  simp only [parcel,h.reset,fees,charge,h.last.1,h.last.2]

theorem sameOutput (x : State) (p : Prices) :
    output r t x p = output s t x p := by
  have act (i : ℕ) : moves r t x i 1 = moves s t x i 1 := funext fun b => h.move x i 1 b
  have emitEq (i : ℕ) : pay r t x p i = pay s t x p i := by
    funext v
    simp only [pay,h.send]
  have countEq : emitCount r t x p = emitCount s t x p := by
    funext i
    simp only [emitCount,h.last.1,h.last.2,LoadFamily.uniformMoves,act,emitEq]
  rw [output,output,countEq]

theorem sameAdvance (l : Layer) : advance r t l = advance s t l := by
  simp only [advance,h.close,parcels,h.sameParcel,h.sameOutput,h.edgeList]

end Sync

#print axioms Sync.send
#print axioms Sync.edgeList
#print axioms Sync.close
#print axioms Sync.sameParcel
#print axioms Sync.sameOutput
#print axioms Sync.sameAdvance
end ClosePool.Shared
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
