import Uniform2752JoinTrailSlot
import Uniform2752JoinSegment

/-! The indexed suffix yields a concrete path for each ordered root
pair. No path hypothesis is required of the launch state. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open JoinSweep (Suffix Forest Plan)
open JoinRecover (Child)
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {p : Place} {l : Layer} {s : MachineState} {n j : Nat}
  {z : Word × Word} {child : Nat → Child} {label : Nat → Nat}

variable {points : Nat → Word → Prop}

theorem choose_at (le : n ≤ depth p l)
    (a : points (2*j) z.1) (b : points (2*j+1) z.2) :
    points (2*j + key p l / 2^n % 2) (choose p l n z) := by
  unfold choose
  split
  next eq =>
    rw [(route_bit le).mp eq,Nat.add_zero]
    exact a
  next ne =>
    have h := mt (route_bit le).mpr ne
    rw [show key p l / 2^n % 2 = 1 by omega]
    exact b

theorem trace_at (valid : ∀ j, 1 < j → j < LowerFrames.count l →
      ∀ x, points j x → Lower.Cell x ∧ 0xc0000 ≤ x.toNat)
    (follow : ∀ j, 1 < j → 2*j+1 < LowerFrames.count l → ∀ x, points j x →
      points (2*j) (Lower.children s x).1 ∧ points (2*j+1) (Lower.children s x).2)
    (lo : 1 ≤ j) (le : n ≤ depth p l) (bound : dest p l j n < LowerFrames.count l)
    (a : points (2*j) z.1) (b : points (2*j+1) z.2) :
    ∃ pairs, Segment p l s n z pairs := by
  induction n generalizing j z with
  | zero =>
    have hi := pair_room bound
    have good : Good z := ⟨valid _ (by omega) (by omega) _ a,
      valid _ (by omega) hi _ b⟩
    exact ⟨fun _ => z,rfl,fun _ _ => good,fun i lt => by omega⟩
  | succ n ih =>
    have hi := pair_room bound
    have good : Good z := ⟨valid _ (by omega) (by omega) _ a,
      valid _ (by omega) hi _ b⟩
    let i := 2*j + key p l / 2^(n+1) % 2
    have nextBound : dest p l i n < LowerFrames.count l := by
      unfold i;rw [route_next];exact bound
    have ii : 1 < i := by unfold i;omega
    have upper := pair_room nextBound
    have chosen : points i (choose p l (n+1) z) := choose_at (j := j) le a b
    obtain ⟨left,right⟩ := follow i ii upper _ chosen
    obtain ⟨ps,tr⟩ := ih (z := Lower.children s (choose p l (n+1) z)) ii.le
      (by omega) nextBound left right
    exact Segment.push good tr

theorem chosen_slot (le : n ≤ depth p l)
    (a : Slot (child (2*j)) z.1) (b : Slot (child (2*j+1)) z.2) :
    Slot (child (2*j + key p l / 2^n % 2)) (choose p l n z) := by
  exact choose_at (points := fun i => Slot (child i)) (j := j) (z := z) le a b

theorem trace_pair (live : Suffix l child label 1 s) (links : Forest l child 1 s)
    (lo : 1 ≤ j) (le : n ≤ depth p l) (bound : dest p l j n < LowerFrames.count l)
    (a : Slot (child (2*j)) z.1) (b : Slot (child (2*j+1)) z.2) :
    ∃ pairs, Segment p l s n z pairs := by
  refine trace_at (points := fun i => Slot (child i)) ?_ ?_ lo le bound a b
  · intro i low high x slot
    exact slot.valid (live i low high) high
  · intro i low high x slot
    exact slot.children (links i low (by omega) high)

theorem root_paths (p : Place) (live : Suffix l child label 1 s)
    (links : Forest l child 1 s) :
    Paths p l s (pointers (child 2)) (pointers (child 3)) := by
  intro x hx y hy
  obtain ⟨pairs,tr⟩ := trace_pair (p := p) (j := 1) (z := (TopBatch.w x,TopBatch.w y)) live links le_rfl le_rfl
    (route_start p l).1 (Slot.output hx) (Slot.output hy)
  exact tr.links

#print axioms trace_at
#print axioms root_paths
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
