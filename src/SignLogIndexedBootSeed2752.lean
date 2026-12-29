import SignLogIndexedBootRange2752
import SignLogCapSeed2752
import SignLogTargetDomain2752

/-! See docs/reduction/SignLogIndexedBootProof2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.CapSeed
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

open Issue (Prefix TracePrefix)
open CapBootRange (either)
open Alias29.U2752.LogCap (bootStop scanStop)
open PathWindow (slice slice_at slice_run)
open ShrincsGolfCandidate.S2795.Wire (query_word)

private theorem span_seed_at : CodeAt im 0x1154 seedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem span_finish_at : CodeAt im 0x11a4 Seed.finishCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem seed_span (pc : s.pc = 0x1154) (state : s.getReg .x2 = 0x18d0)
    (pre : BeforeSeed z s) (h : Hash) :
    Prefix image h either s (Seed.done s (h (seed z))) 30 ∧
    TracePrefix h either s (Seed.done s (h (seed z))) 30 [seed z] := by
  have words : Packet z (Seed.request s) 2 (z.getMem 0) (z.getMem 8) :=
    ⟨⟨rfl, pre.same 48 (by decide), pre.same 56 (by decide), pre.same 64 (by decide),
      pre.same 72 (by decide), rfl⟩, pre.same 0 (by decide), pre.same 8 (by decide)⟩
  have call : Call im s (Seed.request s) 19 19 (seed z) :=
    seed_call (symRun_sound Seed.prepare span_seed_at s pc True.intro)
      ⟨symRun_ecall Seed.prepare span_seed_at s True.intro rfl, rfl, rfl, rfl, rfl⟩ words
  have start : CapBootRange.Inside s := CapBootRange.start (by rw [pc]; decide)
  obtain ⟨p,q⟩ := (CapBootRange.ordinary start call.prep).sound h
  have go : ¬ either (Seed.request s) := by
    have here : (Seed.request s).pc = 0x11a0 := rfl
    unfold either bootStop scanStop
    rw [here]
    decide
  have x := Prefix.hash (h := h) go call.atHash.op call.atHash.mode call.atHash.valid
  have y := TracePrefix.hash (h := h) go call.atHash.op call.atHash.mode call.atHash.valid
  rw [call.atHash.input] at x y
  have ok : Seed.finish.res.obligs (Seed.reply s (h (seed z))) := by
    change accessValid (s.getReg .x2 + 24) 8 = true ∧ accessValid (s.getReg .x2 + 16) 8 = true
    rw [state]
    decide
  have localCode : CodeAt (slice 0x11a4 Seed.finishCode) 0x11a4 Seed.finishCode :=
    slice_at (by decide) (by decide) (by decide)
  have finish : Steps (slice 0x11a4 Seed.finishCode) (Seed.reply s (h (seed z))) 10 10
      (Seed.done s (h (seed z))) :=
    symRun_sound Seed.finish localCode (Seed.reply s (h (seed z))) rfl ok
  have clear : ∀ u : MachineState, (0x11a4 : Word).toNat ≤ u.pc.toNat →
      u.pc.toNat < (0x11a4 : Word).toNat + 4 * Seed.finishCode.length → ¬ either u := by
    intro u lo hi
    have band := And.intro lo hi
    unfold either bootStop scanStop
    rintro (e|e) <;> rw [e] at band <;> exact absurd band (by decide)
  obtain ⟨m,n⟩ := (slice_run span_finish_at clear finish).2.sound h
  exact ⟨p.trans (x.trans m),q.trans (y.trans n)⟩

theorem common_seed (z : MachineState) : common (seed z) := by
  refine ⟨?_,seed_row z⟩
  simp only [seed,block,query_word 1 (by decide) _ (show 0 < 8*1 by decide)]
  change (2 : Word) ≠ 3
  decide

#print axioms seed_span
#print axioms common_seed
end
end Alias29.U2752.SignerLog.Scan.TargetStages.CapSeed
