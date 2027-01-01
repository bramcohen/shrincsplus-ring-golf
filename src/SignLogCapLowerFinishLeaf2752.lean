import SignLogCapLowerPop2752
import SignLogCapLowerShift2752
import SignLogCapLowerTipFinish2752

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

open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
variable {p : Place}

theorem finish_leaf (core : Core l a s) (path : Stack l a s i (d+1))
    (rows : AllRows l a s) (pc : s.pc = tipPC l) (ptr : s.getReg .x4 = addr i)
    (tip : count l / 2 ≤ i) (free : a.len i < capacity l i)
    (ih : Smaller h p l (remaining l a (64*(d+1)+6))) :
    Finish h p l a s (64*(d+1)+6) := by
  have lo := path.nonroot
  have hi := path.bounds.2.1
  have site := core.frames.site core.arena lo hi free ptr core.mode core.ctrl core.root
  have ready := (core.frames.read i (by omega) hi).tip ptr hi tip core.ports
  obtain ⟨u,run,out,arena⟩ := site.finish_tip h tip pc ready
  have deep : 4 ≤ i := by cases l <;> simp only [count,LowerFrames.choose] at tip <;> omega
  have next := path.pop ptr rows out (by intro early; omega)
  have state := core.saved lo hi ptr free out arena
  have depth := path.depth
  have price := tip_pays core.arena.valid deep hi free (by omega : d ≤ 1984)
  have tail := ih state next price.less
  have pass := out.transfer ptr hi
  have maxBlocks : blocks l ≤ 2 := by cases l <;> decide
  exact Until.pay tail (run.weaken maxBlocks le_rfl) ⟨pass.1,pass.2⟩ price

theorem finish_full (core : Core l a s) (path : Stack l a s i (d+1))
    (ptr : s.getReg .x4 = addr i) (pc : s.pc = seekPC l) (full : a.len i = capacity l i) :
    Finish h p l a s (64*(d+1)) := by
  have hi := path.bounds.2.1
  have lo := path.nonroot
  have f := core.frames.read i (by omega) hi
  rcases f.visit lo hi ptr core.root pc full.le with ⟨_,u,run,pos,keep⟩|⟨lt,_⟩
  · have depth := path.depth
    have enough := ample core.arena.valid (by omega : 64*(d+1) ≤ 130000)
    obtain ⟨stop,no⟩ := miss_stop p ((keep.regs .x3 (by decide)).trans core.ctrl) pos
    exact terminal (.steps run (.next rfl)) (pass_kept keep) stop no (Nat.zero_le _) (by omega)
  · omega

#print axioms finish_leaf
#print axioms finish_full
end Alias29.U2752.LogHeap.Meter
