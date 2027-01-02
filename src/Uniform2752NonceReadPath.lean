import Uniform2752NonceReadHeap
import SignLogA5Lower2752

/-! See NonceRun2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Attached (Inputs lower Handoff Layer resultPC pathPC revealSteps advanceCost markBase count)
open Attached.Route (Request Report Following row cursor)
open TargetStages (stop successPC)
open TargetStages.Issue (Prefix TreePath ownerStop)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t u v old decoded : MachineState} {h : Hash} {l : Layer} {p : Place}
    {r k n b : ℕ} {pairs : Lower.Pairs}

open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (recurs throughSteps)
variable {q : Query}

theorem ordinaryInside {c : ℕ} (here : Inside s) (run : Steps Signer.image s n c t) :
    Steps image s n c t := by
  induction run with
  | refl => exact .refl _
  | @step s u t i n c op step rest ih =>
    rcases here with ⟨first,link⟩|rev
    · obtain ⟨same,check⟩ := Direct.fetched validated first op
      refine .step same step (ih ?_)
      unfold checked at check
      cases typ : classify i with
      | none => simp [typ] at check
      | some m =>
        rw [typ] at check
        rw [classify_sound typ] at step
        exact move (m := m) link check step
    · obtain ⟨same,check⟩ := Direct.fetched reveal_valid rev op
      refine .step same step (ih (.inr ?_))
      unfold Direct.checked at check
      split at check
      next e => exact absurd (isEcall_eq e) (ordinaryStep_ne_ecall step)
      next =>
        cases typ : classify i with
        | none => simp [typ] at check
        | some m =>
          rw [typ] at check
          rw [classify_sound typ] at step
          exact Direct.move (m := m) check step

theorem readCut (read : recurs image h q s) (a : Inputs l r k pairs s) (pc : s.pc = resultPC l)
    (hit : s.getReg .x10 = 1) :
    ∃ t j, TreePath h l s t j ∧ j ≤ 684*Lower.depth (lower l) r+682 ∧
      Lower.Output (lower l) r k pairs s t ∧ HT3.PathFrame s t ∧ recurs image h q t := by
  let u := Attached.out s (pathPC l)
  have up : u.pc = Lower.entry (lower l) := by cases l <;> rfl
  have trail : Lower.Trail (lower l) r pairs u := ⟨a.trail.child,a.trail.other,a.trail.next⟩
  obtain ⟨t,j,c,run,cap,_,res,mid⟩ := Lower.to_reveal_framed up a.base a.bound a.row a.cursor a.room
    a.left a.right trail a.table
  have here : Inside u := start (by rw [up]; cases l <;> decide)
  have last : t.pc = successPC l := res.pc
  exact ⟨t,3+j,⟨(selected_both h pc hit).2.trans (before_reveal here run last),last⟩,
    by omega,⟨res.pc,res.base,res.strip,res.lo,res.hi,res.target,res.leafNonce,res.path,res.frame⟩,mid,
    throughSteps (ordinaryInside here run) (throughSteps (selected_both h pc hit).1 read)⟩

theorem readSuffix (read : recurs image h q t) (a : Inputs l r k pairs s)
    (path : Lower.Output (lower l) r k pairs s t) (mid : HT3.PathFrame s t) :
    ∃ v, Prefix image h (nextStop l) t v (revealSteps l + advanceCost l) ∧
      Handoff l r k pairs s v ∧ LowerFrame s t ∧ LowerFrame t v ∧ PathWire.Span t v ∧
      (LogCap.HasCounts v → LogCap.HasCounts t) ∧ recurs image h q v := by
  obtain ⟨u,copy,here,x2,frame,marks⟩ := a.reveal path
  obtain ⟨v,call,jump,base,pad⟩ := Attached.advance here x2
  have out := Attached.assemble a path frame marks jump base pad
  have fr : LowerFrame t v := by
    apply LowerFrame.of_full
    intro x hx
    obtain ⟨ne,bound⟩ := away hx
    have lim := Attached.mark_bounds l
    exact (pad x ne).trans (frame x (by omega))
  have pads : PathWire.SamePads s v := by
    apply (PathWire.same_of_frame mid).trans
    apply PathWire.same_of_range
    intro x lo _
    have := Attached.mark_bounds l
    exact (pad x (by rintro rfl; exact absurd lo (by decide))).trans (frame x (by omega))
  have prev : LowerFrame s t :=
    (LowerFrame.handoff out pads).trans
      (LowerFrame.of_full (fun x hx => (fr.full x hx).symm))
  have safe : ∀ z : MachineState, Direct.inside interior z.pc → ¬ nextStop l z := by
    intro z hz
    cases l with
    | ht2 => exact avoid hz .ht1
    | ht1 => exact avoid hz .ht0
    | ht0 => exact avoid_owner hz
  have go : ¬ nextStop l t := by
    cases l <;> simp only [nextStop,stop,ownerStop,path.pc] <;> decide
  have first : Direct.inside revealWindows t.pc := by rw [path.pc]; cases l <;> decide
  refine ⟨v,reveal_prefix safe first go (copy.trans call),out,prev,fr,?_,?_,throughSteps (ordinaryInside (.inr first) (copy.trans call)) read⟩

  · intro x lo hi
    have := Attached.mark_bounds l
    exact (pad x (by rintro rfl; exact absurd lo (by decide))).trans (frame x (by omega))
  · intro tab
    apply allCounts.preserve tab
    intro x hx
    have lim := hx.bounds
    have := Attached.mark_bounds l
    exact ((pad x (by rintro rfl; exact absurd lim (by decide))).trans (frame x (by omega))).symm

#print axioms ordinaryInside
#print axioms readCut
#print axioms readSuffix
end Alias29.U2752.SignerLog.Scan.PathWindow
