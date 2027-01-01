import SignLogA5JointReturn2752

/-! Carry the banks from the chosen tree to the seed endpoint.
See SignLogA5Startup2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest.SaltWire (seed)
open Uniform2752.Digest (Mark)
open Signer.Scan
open SignerLog (image sub)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages.CapSeed (seed_span)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open SignerLog.Scan.TargetStages.Retry.A5 (StartupBanks BankFrame)

variable {s tree z : MachineState} {μ : Mark}

theorem frameAfterCounts (d : Counted z μ s) (initial : BeforeSeed z z)
    (h : Hash) :
    ∃ u, Prefix image h either s u 3619 ∧ bootStop u ∧ BankFrame s u := by
  obtain ⟨t,run,narrow⟩ := NarrowRun.run d.pc
  have pc := narrow.pc
  have state := narrow.regs .x2 (by decide)
  have keep := narrow.frame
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
  have here : SignerLog.Scan.CapBootRange.Inside s :=
    SignerLog.Scan.CapBootRange.start (by rw [d.pc]; decide)
  have pathRun := ((SignerLog.Scan.CapBootRange.ordinary here run).sound h).1
  refine ⟨u,pathRun.trans (seed_span pc base pre h).1,ready.pc,?_⟩
  intro x lo hi
  exact (ready.high x (by omega)).trans (keep x (by omega))

theorem frameAfterChoice {input : ShrincsGolf.Input sub.sizes .sign} (h : Hash)
    (d : Chosen (initialState sub .sign input) μ tree) :
    ∃ u j, j ≤ 51860 ∧ Prefix image h either (tree.setPC 0x1018) u (j+3619) ∧
      bootStop u ∧ BankFrame tree u := by
  have same : initialState sub .sign input = initialState legacy2752 .sign input :=
    SignerLog.Scan.legacy_initial input
  rw [same] at d
  obtain ⟨s,j,_,cap,_,run,_,_,counts,_,frame⟩ := selected_counts (input := input) d
  obtain ⟨u,pathRun,out,kept⟩ := frameAfterCounts counts (BeforeSeed.initial input) h
  have here : SignerLog.Scan.CapBootRange.Inside (tree.setPC 0x1018) :=
    SignerLog.Scan.CapBootRange.start (by change SignerLog.Scan.CapBootRange.body 0x1018 = true; decide)
  obtain ⟨first,_⟩ := (SignerLog.Scan.CapBootRange.ordinary here run).sound h
  refine ⟨u,j,cap,first.trans pathRun,out,?_⟩
  exact BankFrame.trans (fun x lo _ => frame x (.inr (by omega))) kept

theorem banksAfterCounts (d : Counted z μ s) (initial : BeforeSeed z z)
    (banks : StartupBanks s) (h : Hash) :
    ∃ u, Prefix image h either s u 3619 ∧ bootStop u ∧ StartupBanks u := by
  obtain ⟨u,pre,stop,fr⟩ := frameAfterCounts d initial h
  exact ⟨u,pre,stop,banks.move fr⟩

theorem banksAfterChoice {input : ShrincsGolf.Input sub.sizes .sign} (h : Hash)
    (d : Chosen (initialState sub .sign input) μ tree) (banks : StartupBanks tree) :
    ∃ u j, j ≤ 51860 ∧ Prefix image h either (tree.setPC 0x1018) u (j+3619) ∧
      bootStop u ∧ StartupBanks u := by
  obtain ⟨u,j,cap,pre,stop,fr⟩ := frameAfterChoice (input := input) h d
  exact ⟨u,j,cap,pre,stop,banks.move fr⟩

#print axioms frameAfterCounts
#print axioms frameAfterChoice
#print axioms banksAfterCounts
#print axioms banksAfterChoice
end Alias29.U2752.LogCap.BootProof
