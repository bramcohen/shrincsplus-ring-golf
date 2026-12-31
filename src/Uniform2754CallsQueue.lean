import Uniform2754CallsFamily
import Uniform2754CallsDegrees
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (merkleNodeOf)
noncomputable section
set_option maxHeartbeats 400000
def queue := disc (fun _ _ => true) (List.finRange 5) (List.finRange 5) 10
theorem queue_length : queue.length = 25 := by decide +kernel
theorem queue_once : queue.Nodup :=
 disc_nodup _ _ _ (List.nodup_finRange _) (List.nodup_finRange _) _
def tickets (w : Width) : Fin (Calls.halves w) ↪ (Fin 5 × Fin 5) where
 toFun k := queue.get (k.castLE (by rw [queue_length]; cases w <;> decide))
 inj' := by
  intro i j h
  have e := queue_once.get_inj_iff.mp h
  exact Fin.ext (congrArg (@Fin.val queue.length) e)
def halfTree (w : Width) (p : Position) (i : Fin 128) (x y : Label × Label) :
    Reader Packet Alias29.Shortage.Ans (Quarters × Column (Calls.halves w) 7) (halfRegion p i) :=
 family (tickets w) (by cases w <;> decide) p i x y
#print axioms halfTree
end
end Uniform2754.Calls.Wire
