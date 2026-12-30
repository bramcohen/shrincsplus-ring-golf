import SignLogBootRange2752
import SignLogBootHigh2752
import SignLogBootTop2752
import SignPathStages
import SignLogTargetDomain2752

/-! See docs/reduction/SignLogBootSpan2752.md. -/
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

open Issue (Prefix TracePrefix)
open BootRange (either)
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
  have start : BootRange.Inside s := BootRange.start (by rw [pc]; decide)
  obtain ⟨p,q⟩ := (BootRange.ordinary start call.prep).sound h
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

def BootSpan (s t : MachineState) :=
  ∀ x : Word, 0x70678 ≤ x.toNat → x.toNat < 0x710e0 → t.getMem x = s.getMem x

theorem BootSpan.path (span : BootSpan s z) : PathWire.Span s z :=
  fun x lo hi => span x (by omega) hi

theorem counted_span (d : Counted z mark s) (initial : BeforeSeed z z)
    (zero : s.getMem LOG = 0) (saved : SavedPath.Data tree s)
    (path : BootSpan z s) (words : SeedWords z s) (h : Hash) :
    ∃ u, Prefix image h either s u 3619 ∧ TracePrefix h either s u 3619 [seed z] ∧
      FirstResume z h mark u ∧ BootSpan z (firstScan u) ∧
      Live' z h mark (scanMemoryPlus z h tree) (2^25) 26 initialTape (firstScan u) := by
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
  have high : Stores.Menu.High z (firstScan u) := by
    intro x hx
    exact (resumed_mem u 0 x (.inr (by omega))).trans ((ready.high x (by omega)).trans
      ((keep x (.inr (by omega))).trans (d.frame x (.inr (.inr hx)))))
  have low : SeedWords z (firstScan u) := by
    intro x hx
    have small : x.toNat < 32 := by rcases hx with rfl|rfl <;> decide
    have ne : x ≠ 0x18e0 ∧ x ≠ 0x18e8 := by rcases hx with rfl|rfl <;> decide
    exact (resumed_mem u 0 x (.inl (by omega))).trans
      ((ready.frame x (.inl (by omega)) ne.1 ne.2).trans
        ((keep x (.inl (by omega))).trans (words x hx)))
  have beginAt : BootRange.Inside s := BootRange.start (by rw [d.pc]; decide)
  obtain ⟨x,y⟩ := (BootRange.ordinary beginAt run).sound h
  obtain ⟨p,q⟩ := seed_span pc base pre h
  refine ⟨u,x.trans p,y.trans q,front,?_,add_high live high low⟩
  intro a lo hi
  exact (resumed_mem u 0 a (.inr (by omega))).trans ((ready.high a (by omega)).trans
    ((keep a (.inr (by omega))).trans (path a lo hi)))

end
end Alias29.U2752.SignerLog.Scan.TargetStages
