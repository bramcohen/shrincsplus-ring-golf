import SignLogBoot2752
import SignLogBootNarrow2752
import SignLogSavedHT22752

/-! See docs/reduction/SignLogBootSeed2752.md. -/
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

private theorem seed_at : CodeAt im 0x1154 seedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem finish_at : CodeAt im 0x11a4 Seed.finishCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem seed_link (pc : s.pc = 0x1154) (state : s.getReg .x2 = 0x18d0)
    (pre : BeforeSeed z s) (h : Hash) :
    ExitLink im h s (Seed.done s (h (seed z))) 30 := by
  have words : Packet z (Seed.request s) 2 (z.getMem 0) (z.getMem 8) :=
    ⟨⟨rfl, pre.same 48 (by decide), pre.same 56 (by decide), pre.same 64 (by decide),
      pre.same 72 (by decide), rfl⟩, pre.same 0 (by decide), pre.same 8 (by decide)⟩
  have call : Call im s (Seed.request s) 19 19 (seed z) :=
    seed_call (symRun_sound Seed.prepare seed_at s pc True.intro)
      ⟨symRun_ecall Seed.prepare seed_at s True.intro rfl, rfl, rfl, rfl, rfl⟩ words
  have first : ExitLink im h s (Seed.reply s (h (seed z))) 20 := by
    refine ⟨20,le_rfl,fun fuel => ?_⟩
    rw [show fuel + 20 = fuel + 1 + 19 by omega,call.execute]
    rfl
  have ok : Seed.finish.res.obligs (Seed.reply s (h (seed z))) := by
    change accessValid (s.getReg .x2 + 24) 8 = true ∧ accessValid (s.getReg .x2 + 16) 8 = true
    rw [state]
    decide
  have finish : Steps im (Seed.reply s (h (seed z))) 10 10 (Seed.done s (h (seed z))) :=
    symRun_sound Seed.finish finish_at (Seed.reply s (h (seed z))) rfl ok
  exact first.trans (ExitLink.steps finish)

def scanMemory (z : MachineState) (h : Hash) (tree : MachineState) :=
  withMemory z h (SavedPath.projection tree)

theorem first_link (d : FirstResume z h mark s) (zero : s.getMem LOG = 0)
    (saved : SavedPath.Data tree s) :
    ExitLink im h s (firstScan s) 28 ∧
    Live' z h mark (scanMemory z h tree) (2^25) 26 initialTape (firstScan s) := by
  have kept : SavedPath.Data tree (firstScan s) := saved.transfer fun a ha =>
    resumed_mem s 0 a (by unfold SavedPath.region at ha; omega)
  refine ⟨ExitLink.steps (boot_steps d.pc d.state d.index),
    d.run.2.add_memory (SavedPath.projected.mpr kept), ?_⟩
  apply logInv_nil
  exact (resumed_mem s 0 LOG (by right; decide)).trans zero

theorem counted_link (d : Counted z mark s) (initial : BeforeSeed z z)
    (zero : s.getMem LOG = 0) (saved : SavedPath.Data tree s) (h : Hash) :
    ∃ v, ExitLink im h s v 3647 ∧
      Live' z h mark (scanMemory z h tree) (2^25) 26 initialTape v := by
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
  have front : FirstResume z h mark u := by
    refine ⟨ready.pc,ready.state,ix,paid,ready.saved pre.limits,ready.bitmap pre.bitmap,
      ready.table pre.table,ready.tokens ?_⟩
    intro x
    rw [keep _ (by split <;> decide)]
    exact d.tokens x
  have log : u.getMem LOG = 0 :=
    (ready.high LOG (by decide)).trans ((keep LOG (by decide)).trans zero)
  have data : SavedPath.Data tree u := by
    apply saved.transfer
    intro a ha
    unfold SavedPath.region at ha
    exact (ready.high a (by omega)).trans (keep a (by omega))
  obtain ⟨last,live⟩ := first_link front log data
  exact ⟨_,((ExitLink.steps run).trans (seed_link pc base pre h)).trans last,live⟩

theorem from_counts {sk : SecretKey} {m : Message} {b cap : ℕ}
    (prefixRun : ExitLink im h (tailEntry sk m) s b)
    (d : Counted (tailEntry sk m) mark s) (zero : s.getMem LOG = 0)
    (saved : SavedPath.Data tree s) (budget : b + 3647 ≤ cap) :
    ∃ v, ExitLink im h (tailEntry sk m) v cap ∧
      Live' (tailEntry sk m) h mark (scanMemory (tailEntry sk m) h tree)
        (2^25) 26 initialTape v := by
  have initial : BeforeSeed (tailEntry sk m) (tailEntry sk m) := by
    rw [show tailEntry sk m = initialState images2752 .sign (sk,m) from initial_sign_eq (sk,m)]
    exact BeforeSeed.initial (sk,m)
  obtain ⟨v,finish,live⟩ := counted_link d initial zero saved h
  exact ⟨v,(prefixRun.trans finish).weaken budget,live⟩

end
end Alias29.U2752.SignerLog.Scan.TargetStages
