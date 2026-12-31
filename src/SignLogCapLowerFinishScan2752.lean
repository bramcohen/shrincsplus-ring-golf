import SignLogCapLowerPop2752
import SignLogCapLowerShift2752
import SignLogCapLowerRowFinish2752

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

theorem finish_scan (core : Core l a s) (path : Stack l a s i (d+1))
    (other : Others l a s i) (pc : s.pc = TopSeek.loc (seekPC l) 24)
    (deep : i ∈ below l) (free : a.len i < capacity l i)
    (row : Scanning a s i step r x) (atRow : AtRow s i step r l)
    (ih : Smaller h p l (remaining l a (64*(d+1)+16))) :
    Finish h p l a s (64*(d+1)+16) := by
  have hi := path.bounds.2.1
  have lo := path.nonroot
  have pair : i ∈ pairs l := Finset.mem_Ico.mpr ⟨by omega,(Finset.mem_Ico.mp deep).2⟩
  have depth := path.depth
  have valid := core.arena.valid
  have site := core.frames.site core.arena lo hi free atRow.ptr core.mode core.ctrl core.root
  have b := atRow.bounds core.frames valid deep row core.mode core.root
  obtain ⟨v,le,paid,miss|hit⟩ := site.finish_row p h deep core.ports pc b (row.len.drawn l)
    row.len.peer row.index
  · obtain ⟨t,run,next,pos,chg,_⟩ := miss
    have idle := row.exhaust valid pair atRow.ptr atRow.index next chg
    have rows := (other.scan hi atRow.ptr chg v).restore (.inl ⟨_,idle⟩)
    have point : Point l (a.scan i v) t (64*(d+1)+34) :=
      .down (path.scan v atRow.ptr chg) rows pos (chg.frame.trans atRow.ptr) deep free idle
    have tail := ih (core.changed hi atRow.ptr chg paid.valid) point (paid.pays depth).less
    exact Until.steps tail run (pass_change hi atRow.ptr chg) (paid.pays depth)
  obtain ⟨_,price,t,u,run,chg,out⟩ := hit
  have paidSave := price.pays (by omega : d ≤ 1984)
  have pass := pass_change hi atRow.ptr chg
  rcases out with ⟨tr,pad,stop,no⟩ | ⟨done,arena,tag⟩
  · exact terminal run (pass.trans ⟨tr,pad⟩) stop no
      ((Nat.le_add_right ..).trans paidSave.blocks) ((Nat.le_add_right ..).trans paidSave.cost)
  have ptr := chg.frame.trans atRow.ptr
  have state := core.changed hi atRow.ptr chg paid.valid
  have rows := (other.scan hi atRow.ptr chg v).restore
    (row.match_cursor valid pair atRow.ptr le paid chg)
  have next := (path.scan v atRow.ptr chg).pop ptr rows done tag
  have tail := ih (state.saved lo hi ptr free done arena) next paidSave.less
  have tr := done.transfer ptr hi
  exact Until.pay tail run (pass.trans ⟨tr.1,tr.2⟩) paidSave

#print axioms finish_scan
end Alias29.U2752.LogHeap.Meter
