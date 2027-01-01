import SignLogCapLowerFinishRoot2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (leaf_index)
open LogHeads.Append (pointer)
open LowerFrames (base addr_nat count_le w)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr incWord)
open WordMem
open LowerFrames (seekPC tipPC)
open LogHeads.FreshDraw (RootFresh)
open Uniform2752.Digest (Place)
variable {l : Layer} {a : Account} {s t : MachineState} {i d step : Nat}

open Signer.Scan.Attached.Route.LowerCall (Safe Again)
variable {h : Hash} {x : Word} {r : Nat}

open LogHeads.FreshDraw (drawChild peerChild lower_root_valid root_fresh_descend RootState)
open TopSeek (first_eq)
variable {p : Place}

variable {xs : List Word} {z : Word} {cap budget : Nat}

theorem finish_cycle (core : Core l a s) (rows : AllRows l a s)
    (len : Lengths a 1 step 1)
    (cy : Cycle p l step (partner 1 step) (a.len (partner 1 step))
      (supplier 1 step) (a.len (supplier 1 step)) s xs z cap)
    (room : cap + remaining l a 38 ≤ budget)
    (next : ∀ u, Core l a u → Point l a u 38 → Finish h p l a u 38) :
    Until h p l (Entry p l) s (blocksLeft l a) budget := by
  obtain ⟨u,c,run,le,tr,pad,e,regs,out⟩ := cy
  have cur := core.root_step e regs
  have ready := rows.root_step e
  rcases out with ⟨_,_,fresh⟩ | ⟨_,stop,again⟩
  · have tail := next u cur (.fresh ready fresh.pc fresh.root len.next)
    exact Until.pre tail (.steps run (.next rfl)) ⟨tr,pad⟩ (by omega) (by omega)
  refine ⟨u,0,c,blocksLeft l a,remaining l a 38,.steps run (FixedSegment.next (h := h) (post := fun w => w = u) (s := u) rfl),by omega,by omega,
    ⟨tr,pad⟩,stop,?_⟩
  intro t go
  exact ⟨a,38,cur.resume go,rfl,rfl,.inr ⟨rfl,ready.resume go,step,_,_,len,again h t go⟩⟩

theorem finish_root_back (core : Core l a s) (back : Returning l a s 1 0 step)
    (ih : Smaller h p l (remaining l a 0)) : Finish h p l a s 0 := by
  obtain ⟨i,child⟩ := back.child p core
  have := adjacent 1 step
  obtain ⟨ps,ends,left⟩ := core.arena.indexed (partner 1 step) (by omega)
  obtain ⟨qs,rest,right⟩ := core.arena.indexed (supplier 1 step) (by omega)
  have cycle := child.cycle left right (back.len.small core.arena.valid (root_pair l))
  have price := phases core.arena.valid (q := 0) (k := 38) (d := 34)
    (by decide) (by decide) (by decide)
  have rows : AllRows l a s := by
    intro j hj
    have := Finset.mem_Ico.mp hj
    exact back.rows j hj (by omega)
  exact finish_cycle core rows back.len cycle price.cost (fun _ c pt => ih c pt price.less)

theorem finish_pending (h : Hash) (core : Core l a s) (hold : Suspended p l a s)
    (next : ∀ u, Core l a u → Point l a u 38 → Finish h p l a u 38) :
    Until h p l (Entry p l) s (blocksLeft l a) (remaining l a 38+56) := by
  obtain ⟨rows,step,xs,z,len,pending⟩ := hold
  have cycle := pending.cycle (len.small core.arena.valid (root_pair l))
  exact finish_cycle core rows len cycle (by omega) next

#print axioms finish_cycle
#print axioms finish_root_back
#print axioms finish_pending
end Alias29.U2752.LogHeap.Meter
