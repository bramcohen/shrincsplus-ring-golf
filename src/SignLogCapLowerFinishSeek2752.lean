import SignLogCapLowerFinishLeaf2752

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

variable {q : Nat}

theorem finish_down (core : Core l a s) (path : Stack l a s i (d+1))
    (rows : AllRows l a s) (pc : s.pc = seekPC l) (ptr : s.getReg .x4 = addr i)
    (deep : i ∈ below l) (free : a.len i < capacity l i) (idle : Idle a s i step)
    (phase : q ≤ 64*(d+1)+34) (ih : Smaller h p l (remaining l a q)) :
    Finish h p l a s q := by
  obtain ⟨t,run,pos,keep,node⟩ := idle.down core.frames deep free ptr core.root core.mode pc
    core.arena.valid
  have z := Finset.mem_Ico.mp deep
  have wait : Waiting l a s i step := ⟨Finset.mem_Ico.mpr ⟨by omega,z.2⟩,
    idle.ctrl,idle.len,fun _ => ⟨idle.index,free⟩⟩
  have next := (path.push wait).kept keep
  have depth := next.depth
  have price := phases core.arena.valid (q := q) (k := 64*(d+1+1)) (d := 18)
    (by omega) (by omega) (by decide)
  have tail := ih (core.kept keep) (.seek next (rows.kept keep) pos node) price.less
  exact Until.steps tail run (pass_kept keep) price

theorem finish_seek (core : Core l a s) (path : Stack l a s i (d+1))
    (rows : AllRows l a s) (pc : s.pc = seekPC l) (ptr : s.getReg .x4 = addr i)
    (ih : Smaller h p l (remaining l a (64*(d+1)))) :
    Finish h p l a s (64*(d+1)) := by
  have hi := path.bounds.2.1
  have lo := path.nonroot
  have depth := path.depth
  have len := core.arena.valid.length _ lo hi
  rcases Nat.lt_or_eq_of_le len with free|full
  case inr => exact finish_full core path ptr pc full
  by_cases tip : count l/2 ≤ i
  · have f := core.frames.read i (by omega) hi
    rcases f.visit lo hi ptr core.root pc len with ⟨bad,_⟩|⟨_,u,run,pos,node,keep⟩
    · omega
    rw [if_pos tip] at pos
    have price := phases core.arena.valid (q := 64*(d+1)) (k := 64*(d+1)+6)
      (d := 6) (by omega) (by omega) (by decide)
    have next : Point l a u (64*(d+1)+6) := .leaf (path.kept keep) (rows.kept keep)
      (pos.trans (by cases l <;> rfl)) node tip free
    exact Until.steps (ih (core.kept keep) next price.less) run (pass_kept keep) price
  have deep : i ∈ below l := Finset.mem_Ico.mpr ⟨lo,by omega⟩
  rcases rows i deep with ⟨step,idle⟩|⟨step,r,row⟩
  · exact finish_down core path rows pc ptr deep free idle (by omega) ih
  obtain ⟨t,run,pos,keep,atRow⟩ := row.resume core.frames deep free ptr core.root
    core.mode pc core.arena.valid
  have price := phases core.arena.valid (q := 64*(d+1)) (k := 64*(d+1)+16)
    (d := 15) (by omega) (by omega) (by decide)
  have next : Point l a t (64*(d+1)+16) := .scan (path.kept keep)
    ((rows.kept keep).others i) pos deep free (row.kept keep) atRow
  exact Until.steps (ih (core.kept keep) next price.less) run (pass_kept keep) price

#print axioms finish_down
#print axioms finish_seek
end Alias29.U2752.LogHeap.Meter
