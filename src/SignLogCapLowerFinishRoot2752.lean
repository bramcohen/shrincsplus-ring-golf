import SignLogCapLowerShift2752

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

theorem root_pair (l : Layer) : 1 ∈ pairs l := by
  rw [pairs,Finset.mem_Ico]; cases l <;> decide

theorem root_addresses (step : Nat) :
    drawChild 0x92040 step = addr (supplier 1 step) ∧
    peerChild 0x92040 step = addr (partner 1 step) := by
  rcases show step%2 = 0 ∨ step%2 = 1 by omega with e|e <;>
    rw [drawChild,peerChild,supplier,partner,e] <;> decide

theorem finish_fresh (core : Core l a s) (rows : AllRows l a s) (pc : s.pc = seekPC l)
    (fresh : RootFresh s 0x92040 step) (len : Lengths a 1 step 0)
    (ih : Smaller h p l (remaining l a 38)) : Finish h p l a s 38 := by
  obtain ⟨u,run,pos,node,_,_,_,_,_,keep,_⟩ := root_fresh_descend (lower_window l) pc fresh
  have wait : Waiting l a s 1 step :=
    ⟨root_pair l,⟨fresh.toRootState.stepWord,fresh.curZero⟩,len,by intro bad; omega⟩
  have path := (Stack.push .root wait).kept keep
  have price := phases core.arena.valid (q := 38) (k := 64*1) (d := 13)
    (by decide) (by decide) (by decide)
  have point := Point.seek path (rows.kept keep) pos (node.trans (root_addresses step).1)
  exact Until.steps (ih (core.kept keep) point price.less) run (pass_kept keep) price

theorem Returning.child (p : Place) (core : Core l a s) (back : Returning l a s 1 d step) :
    ∃ z, ChildBack p l step (partner 1 step) (a.len (partner 1 step))
      (supplier 1 step) (a.len (supplier 1 step)) s z := by
  have pair := root_pair l
  have small := back.len.small core.arena.valid pair
  have root := core.frames.read 1 le_rfl (by cases l <;> decide)
  have left := root.left
  rw [if_pos (Finset.mem_Ico.mp pair).2] at left
  have st : RootState s 0x92040 step := by
    refine ⟨lower_root_valid,by omega,core.root,core.mode,left,?_⟩
    change (TopSeek.word s (addr 1) 24).toNat = _
    rw [back.ctrl.index,bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨z,label⟩ := back.label rfl
  obtain ⟨draw,peer⟩ := root_addresses step
  have := adjacent 1 step
  have countOk : 4 ≤ count l := by cases l <;> decide
  have k := core.frames.read (supplier 1 step) (by omega) (by omega)
  have j := core.frames.read (partner 1 step) (by omega) (by omega)
  have valid := back.len.drawn l
  refine ⟨z,back.pc,core.ctrl,st,back.ctrl.cur,back.ptr.trans draw.symm,?_,?_,?_,
    valid.lt,label,core.arena.toForest.trail p valid⟩
  · rw [draw,k.par,show supplier 1 step / 2 = 1 by omega]; rfl
  · rw [draw,first_eq,k.base]
  · rw [peer]
    have hi : partner 1 step < count l := by omega
    exact (TopSeek.word_eq_getWord32 (frame_low hi).1.align s 8).symm.trans j.limit

#print axioms finish_fresh
#print axioms Returning.child
end Alias29.U2752.LogHeap.Meter
