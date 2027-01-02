import SignLogCapRestore2752
import SignLogCapInstalled2752
import SignFirstScan
import SignLogPaid2752
import SignLogCapNarrow2752
import SignUpperStartup
import SignGateTrace

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

section
open Alias29.Contest
open Signer.Scan (FirstResume restored)
open SignerLog.Scan (Both logInv_nil)
open Uniform2752.Digest (Mark)
attribute [local irreducible] SaltWire.index SaltWire.hide

theorem first {entry tree s : MachineState} {h : Hash} {mark : Mark}
    (d : FirstResume entry h mark s) (zero : s.getMem SignerLog.Log.LOG = 0)
    (counts : Signer.Scan.allCounts (Signer.Scan.Bitmap.mem s))
    (path : Signer.Scan.SavedPath.Data tree s)
    (high : ∀ x : Word, 0xff6000 ≤ x.toNat → s.getMem x = entry.getMem x)
    (seed : ∀ x : Word, x = 16 ∨ x = 24 → s.getMem x = entry.getMem x)
    (stored : StoredRoot tree s mark) (pads : PadZero s) :
    FixedSegment SignerLog.image h (Ready entry tree h mark 0 0) s 0 33 := by
  have paid : (s.getMem 0x18d8).toNat = 0 := by rw [d.paid]; rfl
  have run := resume_steps installed d.pc d.state (i := 0) (j := 0)
    (by decide) (by decide) d.index paid
  have data : Carry entry tree h mark s := ⟨d.saved,d.table,d.tokens,path,high,seed,counts,stored,pads⟩
  have both : Both [] s := ⟨d.bitmap,logInv_nil zero⟩
  let u := (restored (resumed s)).setPC (guardPC 0 0)
  have keep (x : Word) (hx : x.toNat < 4096 ∨ 4160 ≤ x.toNat) :
      u.getMem x = s.getMem x := Signer.Scan.resumed_mem s 0 x hx
  have b : Carry entry tree h mark u :=
    data.transfer fun x hx => keep x (by have := hx.away; omega)
  have bound : u.getReg .x26 = limit 0 :=
    returned_limit (s := called s) d.state paid (by decide)
  have active : Active 0 0 := by decide
  have init : ScanAt entry tree h mark [] 0 0 u := by
    refine ⟨active,le_rfl,rfl,?_,?_,?_,?_,bound,?_,rfl,?_,
      ⟨d.state,rfl,rfl,rfl,rfl,rfl,rfl,rfl,b.table,b.tokens⟩,b⟩
    · have msg := d.saved.message
      exact ⟨rfl,msg 48 (by decide),msg 56 (by decide),msg 64 (by decide),msg 72 (by decide),rfl⟩
    · change s.getMem (s.getReg .x2 + 16) = _
      rw [d.state]
      exact d.saved.lo
    · change s.getMem (s.getReg .x2 + 24) = _
      rw [d.state]
      exact d.saved.hi
    · change s.getMem (s.getReg .x2) = _
      rw [d.state]
      exact d.index
    · rw [keep _ (by decide)]
      exact paid
    · exact both.frame fun x hx => keep x (.inr (by have := history_band hx; omega))
  exact .steps run (.next ⟨[],init⟩)
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Contest.SaltWire Alias29.Contest.SaltWire.Machine
open Alias29.Contest.SaltWire.Machine.Example (seedCode)
open Alias29.U2752.Signer.Scan
open SignerLog.Scan
open SignerLog (image)
open Alias29.U2752.SignerLog.Log (LOG)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
open scoped Classical
noncomputable section
attribute [local irreducible] seed SaltWire.index

variable {s z : MachineState} {h : Hash} {mark : Mark} {tree : MachineState}

private theorem seed_at : CodeAt image 0x1154 seedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem finish_at : CodeAt image 0x11a4 Seed.finishCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem seed_run (pc : s.pc = 0x1154) (state : s.getReg .x2 = 0x18d0)
    (pre : BeforeSeed z s) (h : Hash) :
    FixedSegment image h (Eq (Seed.done s (h (seed z)))) s 1 29 := by
  have words : Packet z (Seed.request s) 2 (z.getMem 0) (z.getMem 8) :=
    ⟨⟨rfl, pre.same 48 (by decide), pre.same 56 (by decide), pre.same 64 (by decide),
      pre.same 72 (by decide), rfl⟩, pre.same 0 (by decide), pre.same 8 (by decide)⟩
  have call : Call image s (Seed.request s) 19 19 (seed z) :=
    seed_call (symRun_sound Seed.prepare seed_at s pc True.intro)
      ⟨symRun_ecall Seed.prepare seed_at s True.intro rfl, rfl, rfl, rfl, rfl⟩ words
  have ok : Seed.finish.res.obligs (Seed.reply s (h (seed z))) := by
    change accessValid (s.getReg .x2 + 24) 8 = true ∧ accessValid (s.getReg .x2 + 16) 8 = true
    rw [state]
    decide
  have finish : Steps image (Seed.reply s (h (seed z))) 10 10 (Seed.done s (h (seed z))) :=
    symRun_sound Seed.finish finish_at (Seed.reply s (h (seed z))) rfl ok
  have trace : TFixed image h (Eq (Seed.done s (h (seed z)))) (Seed.request s)
      [seed z] ((seed z).blocks + 0) (10+0) :=
    .hash call.atHash (.steps finish (.next rfl))
  rw [call.one] at trace
  exact .steps call.prep trace.toFixed

theorem counted {prev : MachineState} (built : Signer.Counts.Done prev s)
    (d : Counted z mark s) (initial : BeforeSeed z z)
    (stored : StoredRoot tree s mark) (pads : PadZero s)
    (zero : s.getMem LOG = 0) (saved : SavedPath.Data tree s)
    (words : ∀ x : Word, x = 16 ∨ x = 24 → s.getMem x = z.getMem x) (h : Hash) :
    FixedSegment image h (LogCap.Ready z tree h mark 0 0) s 1 3651 := by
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
  have high : ∀ x : Word, 0xff6000 ≤ x.toNat → u.getMem x = z.getMem x := by
    intro x hx
    exact (ready.high x (by omega)).trans
      ((keep x (.inr (by omega))).trans (d.frame x (.inr (.inr hx))))
  have low : ∀ x : Word, x = 16 ∨ x = 24 → u.getMem x = z.getMem x := by
    intro x hx
    have small : x.toNat < 32 := by rcases hx with rfl|rfl <;> decide
    have ne : x ≠ 0x18e0 ∧ x ≠ 0x18e8 := by rcases hx with rfl|rfl <;> decide
    exact (ready.frame x (.inl (by omega)) ne.1 ne.2).trans
      ((keep x (.inl (by omega))).trans (words x hx))
  refine .steps run ((seed_run pc base pre h).bind (b' := 0) (o' := 33) ?_)
  intro v eq
  cases eq
  have root : StoredRoot tree u mark := by
    apply stored.transfer
    intro x hx
    have range : 4992 ≤ x.toNat ∧ x.toNat < 5040 := by
      simp only [RootQuotientWord,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with (rfl|rfl)|(rfl|rfl|rfl|rfl) <;> decide
    have ne : x ≠ 0x18e0 ∧ x ≠ 0x18e8 := by
      constructor <;> rintro rfl <;> exact absurd range (by decide)
    exact (ready.frame x (by omega) ne.1 ne.2).trans (keep x (by omega))
  have blank : PadZero u := by
    intro x hx
    have := hx.bounds
    exact (ready.high x (by omega)).trans ((keep x (by omega)).trans (pads x hx))
  exact first front log (allCounts.from_rows built narrow (fun x hx => ready.high x (by omega))) data high low root blank

end
end

end Alias29.U2752.LogCap
