import SignLogCapLowerFinishCycle2752
import SignLogCapLowerFinishSeek2752
import SignLogCapLowerFinishScan2752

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

theorem finish_back (core : Core l a s) (back : Returning l a s i d step)
    (ih : Smaller h p l (remaining l a (64*d))) : Finish h p l a s (64*d) := by
  have bounds := back.path.bounds
  cases d with
  | zero =>
    have eq := bounds.2.2.2.mp rfl
    subst i
    exact finish_root_back core back ih
  | succ n =>
    have lo := back.path.nonroot
    have depth := back.path.depth
    have deep : i ∈ below l := Finset.mem_Ico.mpr ⟨lo,(Finset.mem_Ico.mp back.inner).2⟩
    have row : Scanning a s i step 0 0 :=
      ⟨back.ctrl,back.len,(back.lower lo).1,Nat.zero_le _⟩
    obtain ⟨u,path,pc,keep,atRow⟩ := row.up core.frames core.arena.valid deep back.pc back.ptr
    have point : Point l a u (64*(n+1)+16) := .scan (back.path.kept keep)
      (back.rows.kept keep) pc deep (back.lower lo).2 (row.kept keep) atRow
    have price := phases core.arena.valid (q := 64*(n+1)) (k := 64*(n+1)+16) (d := 6)
      (by omega) (by omega) (by decide)
    exact Until.steps (ih (core.kept keep) point price.less) path (pass_kept keep) price

theorem finish_case (core : Core l a s) (point : Point l a s q)
    (ih : Smaller h p l (remaining l a q)) : Finish h p l a s q := by
  cases point with
  | fresh rows pc root len => exact finish_fresh core rows pc root len ih
  | seek path rows pc ptr => exact finish_seek core path rows pc ptr ih
  | leaf path rows pc ptr tip free => exact finish_leaf core path rows pc ptr tip free ih
  | down path rows pc ptr deep free idle =>
    exact finish_down core path rows pc ptr deep free idle le_rfl ih
  | scan path rows pc deep free row atRow =>
    exact finish_scan core path rows pc deep free row atRow ih
  | back ret => exact finish_back core ret ih

theorem finish_point (h : Hash) (p : Place) (core : Core l a s) (point : Point l a s q) :
    Finish h p l a s q := by
  suffices ∀ fuel, ∀ {b u k}, Core l b u → Point l b u k →
      remaining l b k = fuel → Finish h p l b u k from this _ core point rfl
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro a s q core point eq
    apply finish_case core point
    intro b u k next pos lt
    rw [eq] at lt
    exact ih _ lt next pos rfl

theorem finish_entry (h : Hash) {b o : Nat} (entry : Entry p l s b o) :
    Until h p l (Entry p l) s b (o+56) := by
  obtain ⟨a,q,core,rfl,rfl,here|⟨rfl,hold⟩⟩ := entry
  · obtain ⟨u,c,n,left,rest,path,blocks,cost,pass,stop,tail⟩ := finish_point h p core here
    exact ⟨u,c,n,left,rest,path,blocks,by omega,pass,stop,tail⟩
  · exact finish_pending h core hold (fun _ state pt => finish_point h p state pt)

#print axioms finish_back
#print axioms finish_case
#print axioms finish_point
#print axioms finish_entry
end Alias29.U2752.LogHeap.Meter
