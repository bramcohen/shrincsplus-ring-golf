import Uniform2754CallsDiscover

/-! In the private part of a good search, all returned values come
from the packet columns. This also identifies the complete lists of
inputs used at the two private joins. -/
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 2500

variable (w : Width)

theorem half_inputs (a : Quarters) (h : Goodn merkleNodeOf rsd (halfShape w) (tips w a)) :
    lst merkleNodeOf rsd (halfShape w) (tips w a) =
      (List.finRange (HSize w)).map (halfKey w a) := by
  change Goodn merkleNodeOf rsd (.join 0 (HSize w) (.tip 5) (.tip 5)) (tips w a) at h
  erw [Goodn] at h
  have le : HSize w ≤ queue.length := by rw [queue_length]; cases w <;> decide
  exact all_pairs (tickets w) (by decide) (a.1 0) (a.2 0) h.2.1 h.2.2.1 le (fun _ => rfl)

theorem half_values (a : Side w) (z : Answers)
    (h : Goodn merkleNodeOf rsd (halfShape w) (tips w a.1)) :
    vls merkleNodeOf rsd (halfShape w) (sideTape w (a,z)) = labels (a.2 0) := by
  unfold vls
  change (lst merkleNodeOf rsd (halfShape w) (tips w a.1)).map _ = _
  rw [half_inputs w a.1 h]
  erw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact congrArg merkleNodeOf (side_lookup w a z i)

theorem owner_inputs (a : Both w) (z : Answers × Answers)
    (h : Goodn merkleNodeOf rsd (privateShape w) (subTape w (a,z))) :
    lst merkleNodeOf rsd (privateShape w) (subTape w (a,z)) =
      (List.finRange (rootCount w)).map (ownerKey w a) := by
  change Goodn merkleNodeOf rsd (.join 0 (rootCount w) (halfShape w) (halfShape w)) (subTape w (a,z)) at h
  erw [Goodn] at h
  let l := vls merkleNodeOf rsd (halfShape w) (sideTape w (a.1,z.1))
  let r := vls merkleNodeOf rsd (halfShape w) (sideTape w (a.2,z.2))
  have hl : l = labels (a.1.2 0) := half_values w a.1 z.1 h.1.1
  have hr : r = labels (a.2.2 0) := half_values w a.2 z.2 h.1.2
  have nl : l.Nodup := h.2.1
  have nr : r.Nodup := h.2.2.1
  change (disc (eqr (rsd 0)) l r (l.length+r.length)).take (rootCount w) = _
  rw [hl,hr]
  rw [hl] at nl
  rw [hr] at nr
  exact all_pairs (rootTickets w) (small w) (a.1.2 0) (a.2.2 0) nl nr (rootLength w)
    (fun _ => rfl)

theorem owner_values (a : Bundle w) (z : Pads)
    (h : Goodn merkleNodeOf rsd (privateShape w) (subTape w (a.1,z.1))) :
    vls merkleNodeOf rsd (privateShape w) (ownerTape w (a,z)) = labels a.2 := by
  unfold vls
  change (lst merkleNodeOf rsd (privateShape w) (subTape w (a.1,z.1))).map _ = _
  rw [owner_inputs w a.1 z.1 h]
  erw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact congrArg merkleNodeOf (owner_lookup w a z i)

#print axioms half_values
#print axioms owner_values
end
end Uniform2754.Calls.Wire
