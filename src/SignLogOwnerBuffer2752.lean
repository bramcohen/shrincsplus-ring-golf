import SignLogOwnerOmitMove2752
import SignLogOwnerInitial2752
import SignLogBootSpan2752

/-! Follow the normalized startup through the two stop tests. Only
the words skipped by the normalized opening need this extra frame. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Contest.SaltWire Alias29.Contest.SaltWire.Machine
open Alias29.Contest.SaltWire.Machine.Example (seedCode)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Log (LOG)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local irreducible] seed SaltWire.index

variable {s z : MachineState} {h : Hash} {mark : Mark} {tree : MachineState}
open Issue (Prefix)
open BootRange (either)
open OwnerFinish (Omitted)

theorem omitted_seed (d : Counted z mark s) (initial : BeforeSeed z z)
    (zero : Omitted s) (h : Hash) :
    ∃ u, Prefix image h either s u 3619 ∧ u.pc = 0x11cc ∧
      u.getReg .x2 = 0x18d0 ∧ u.getMem 0x18d0 = 0 ∧ Omitted (firstScan u) := by
  obtain ⟨t,run,pc,state,keep⟩ := BootNarrow.run d.pc
  have base := state.trans d.state
  have pre : BeforeSeed z t := by
    apply (initial.keep d.frame).keep
    intro a w
    apply keep
    rcases w with w | hist | hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at w
      rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · unfold Bitmap.Region at hist
      omega
    · omega
  let u := Seed.done t (h (seed z))
  have ready : Seed.Ready z h t u := Seed.ready base pre.same h
  obtain ⟨ix,paid⟩ := ready.counters pre.index pre.paid
  have start : BootRange.Inside s := BootRange.start (by rw [d.pc]; decide)
  have path := ((BootRange.ordinary start run).sound h).1
  refine ⟨u,path.trans (seed_span pc base pre h).1,ready.pc,ready.state,ix,zero.transfer ?_⟩
  intro x lo _
  exact (resumed_mem u 0 x (by omega)).trans ((ready.high x (by omega)).trans (keep x (by omega)))

variable {sk : SecretKey} {m : Message} {a : ℕ}

theorem TopTravel.omitted (top : TopTravel sk m h mark a) (room : a ≤ CYCLE_LIMIT)
    (zero : Omitted (topRun sk m h).1) : Omitted (evalWithAnswerFn h (startup sk m)) := by
  have same : tailEntry sk m = initialState images2752 .sign (sk,m) := initial_sign_eq _
  have choice := top.chosen
  rw [same] at choice
  obtain ⟨s,j,cost,hj,_,run,_,_,d,keep⟩ := selected_counts choice
  have beginAt : BootRange.Inside ((topRun sk m h).1.setPC 0x1018) := BootRange.start (by
    change BootRange.body 0x1018 = true
    decide)
  have path := ((BootRange.ordinary beginAt run).sound h).1
  have empty : Omitted s := zero.transfer fun x lo _ => keep x (by omega)
  obtain ⟨u,last,pc,state,ix,clear⟩ := omitted_seed d (BeforeSeed.initial (sk,m)) empty h
  have front := ((enter_quiet sk m).sound h).1.trans top.before
  have pre := ((front.trans ((leave_quiet top.pc top.hit).sound h).1).trans path).trans last
  let total := 4 + (topRun sk m h).2.steps + 1 + j + 3619
  have enough : total + 28 ≤ a := by have := top.budget; unfold total; omega
  have done : either u := .inl pc
  have reached := pre.finish (.inl done) (show total ≤ CYCLE_LIMIT by omega)
  have endState : (evalWithAnswerFn h (bothRun sk m)).1 = u := congrArg Prod.fst reached
  have ticks : (evalWithAnswerFn h (bothRun sk m)).2.steps = total := congrArg Prod.snd reached
  have order : bootStop (evalWithAnswerFn h (bothRun sk m)).1 := by rw [endState]; exact pc
  have pivot : (bootRun sk m h).1 = u := (boot_before_scan order (by omega)).1.trans endState
  have start := (startup_first order (by omega)
    (by rw [pivot]; exact state) (by rw [pivot]; exact ix)).1
  rw [start,pivot]
  exact clear

#print axioms omitted_seed
#print axioms TopTravel.omitted
end
end Alias29.U2752.SignerLog.Scan.TargetStages
