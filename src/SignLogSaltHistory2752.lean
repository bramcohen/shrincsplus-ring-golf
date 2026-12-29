import SignLogSaltTarget2752
import SignLogPaid2752

/-!
On the redesigned image, follow a refreshed message digest to the next scan, final
rejection test, or paid prologue. A bare target miss never needs a history premise.
A match reads the coordinates, tests the row and pair, and consults the failure log
only if both bitmap tests pass. On the capped image (`SignLogCapLive2752`) the next scan is
at `0x1238` only while the next index is below the cap `limitOf s`; the model trace `issuedOf`
does not see the cap, so `HistoryExit.issued` states the machine side with `limitOf s`.
-/

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.U2752.Signer.Scan (Frame Advanced Paying TargetReads)
open Alias29.U2752.SignerLog.Cap (Ready advance tested limitOf)
open Alias29.U2752.Signer.Scan.Bitmap (inv mem)
open Alias29.U2752.Signer.Scan.Coordinates (Limits)
open Alias29.U2752.SignerLog.Keys (LogInv)
open Alias29.U2752.SignLoop.Counter (TPrefix)
open Uniform2752.Digest (Mark Place pick)
open Uniform2752.Loop (History issuedOf nonce baseOf)
open Uniform2752.GiveUp.Phys (selectPhys jobPhys)
open Uniform2752.Refresh
open Uniform2754.Calls.Digest (Stage)
open DigestGate (ticks)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 900000
attribute [local irreducible] seed SaltWire.index

variable {entry s t : MachineState} {g : Hash} {i : ℕ} {mark : Mark}
  {a : BitVec 256} {fs : History Place} {p : Place}

/-- The history premises are used only on a match at the target comparisons. -/
structure HistoryReads (s : MachineState) (fs : History Place) : Prop where
  limits : Limits s
  bitmap : inv fs (mem s)
  log : LogInv fs s

/-- Every route increments x25 exactly once. On a skip, all saved registers except
x25 are back in place, including x28 to x30 after a history rejection. -/
structure HistoryExit (s : MachineState) (i : ℕ) (mark : Mark) (fs : History Place)
    (a : BitVec 256) (t : MachineState) : Prop extends Advanced s t i a where
  route :
    (selectPhys mark fs a = none ∧ t.pc = (if i+1 < limitOf s then 0x1238 else 0x136c) ∧
      Frame s (t.setReg .x25 (s.getReg .x25))) ∨
    ∃ p, selectPhys mark fs a = some p ∧ Paying s t i a p

theorem HistoryExit.skip (out : HistoryExit s i mark fs a t)
    (miss : selectPhys mark fs a = none) :
    t.pc = (if i+1 < limitOf s then 0x1238 else 0x136c) ∧
      Frame s (t.setReg .x25 (s.getReg .x25)) := by
  rcases out.route with ⟨_, yes⟩ | ⟨_, hit, _⟩
  · exact yes
  · rw [miss] at hit; cases hit

theorem HistoryExit.paying (out : HistoryExit s i mark fs a t)
    (hit : selectPhys mark fs a = some p) : Paying s t i a p := by
  rcases out.route with ⟨miss, _⟩ | ⟨q, selected, pay⟩
  · rw [miss] at hit; cases hit
  · cases Option.some.inj (selected.symm.trans hit)
    exact pay

theorem HistoryExit.again (out : HistoryExit s i mark fs a t)
    (ready : Ready entry g i s) (more : i+1 < limitOf s) (miss : selectPhys mark fs a = none) :
    Ready entry g (i+1) t := by
  obtain ⟨pc, frame⟩ := out.skip miss
  have hd := frame.header ready.header
  have lim : limitOf t = limitOf s := by
    unfold limitOf
    rw [out.outside _ Alias29.U2752.SignerLog.Cap.paid_out]
  exact ⟨pc.trans (if_pos more), ⟨hd.first,hd.m0,hd.m1,hd.m2,hd.m3,hd.pad⟩,
    (out.keep _ (by decide)).trans ready.lo, (out.keep _ (by decide)).trans ready.hi,
    out.counter, by rw [lim]; exact (out.keep _ (by decide)).trans ready.limit⟩

/-- After a skip, the next digest can use the target premises from before this scan. -/
theorem HistoryExit.next_reads {b : BitVec 256} (out : HistoryExit s i mark fs a t)
    (miss : selectPhys mark fs a = none) (target : TargetReads s mark b) :
    TargetReads t mark b := by
  have keep := target_reads_frame (out.skip miss).2 target
  exact ⟨keep.state, keep.lut, keep.period, keep.radix, keep.stride, keep.offset,
    keep.first, keep.second, keep.lookup, keep.token⟩

/-- No route writes to the bitmaps, limits or log before the paid prologue. -/
theorem HistoryExit.preserve (out : HistoryExit s i mark fs a t)
    (inputs : HistoryReads s fs) : HistoryReads t fs := by
  refine ⟨inputs.limits.preserve ?_,
    Alias29.U2752.Signer.Scan.Bitmap.preserve inputs.bitmap
      (fun x hx => out.outside x hx.outside),
    inputs.log.frame (fun j hj => out.outside _ (log_outside j hj))⟩
  intro x hx
  refine out.outside x ⟨?_,?_,.inr (by omega)⟩ <;> intro e <;> rw [e] at hx <;>
    exact absurd hx (by decide)

/-- The ordinary suffix after the comparisons. A direct miss takes two cycles.
After a history rejection the six restore instructions and the budget test take seven cycles. -/
theorem pick_history (ready : Ready entry g i s) (live : i < 2^25)
    (setup : TargetReads s mark a) (exit : PickExit s mark a t)
    (history : ∀ p, pick mark a = some p → HistoryReads s fs) :
    ∃ u k c, Steps image t k c u ∧ k ≤ c ∧ c ≤ 322 ∧ (pick mark a = none → c = 2) ∧
      HistoryExit s i mark fs a u := by
  cases picked : pick mark a with
  | none =>
    have run := skip' ready live (exit.miss.mpr picked) exit.frame
    have adv : Advanced s (advance t i) i a := by
      refine ⟨rfl, ?_, exit.memory⟩
      intro r hr
      refine Eq.trans ?_ (exit.frame.regs r ?_)
      · cases r <;> first | rfl | exact absurd hr (by decide)
      · cases r <;> first | decide | exact absurd hr (by decide)
    have apc : (advance t i).pc = (if i+1 < limitOf s then 0x1238 else 0x136c) := by
      show (if i+1 < limitOf t then _ else _) = _
      rw [Alias29.U2752.SignerLog.Cap.Frame.limitOf exit.frame]
    refine ⟨_, _, _, run, le_rfl, by decide, fun _ => rfl, adv, .inl ⟨?_, apc, ?_⟩⟩
    · unfold selectPhys
      rw [picked]
      rfl
    · refine ⟨?_, exit.frame.mem⟩
      intro r hr
      by_cases e : r = .x25
      · subst r; rfl
      · refine Eq.trans ?_ (exit.frame.regs r hr)
        cases r <;> first | rfl | exact absurd rfl e
  | some p =>
    obtain ⟨lim, ok, log⟩ := history p picked
    have jump := jump' (exit.matched.mpr ⟨p, picked⟩)
    obtain ⟨j, d, v, run, le, cap, result⟩ := history' ready ok lim log picked
      (t := t.setPC 0x1378) rfl (exit.frame.setPC _) exit.memory
    rcases result with ⟨skip, pc, adv⟩ | ⟨hit, pay⟩
    · have restore := restore_steps' pc live (Alias29.U2752.SignerLog.Cap.bound_le _) adv.counter
        ((adv.keep _ (by decide)).trans ready.limit)
      have next : Advanced s (tested v (i+1) (limitOf s)) i a := by
        refine ⟨adv.counter, ?_, adv.memory⟩
        intro r hr
        refine Eq.trans ?_ (adv.keep r hr)
        cases r <;> first | rfl | exact absurd hr (by decide)
      refine ⟨_, _, _, (jump.trans run).trans restore, by omega, by omega,
        by simp, next, .inl ⟨skip, rfl, ?_⟩⟩
      refine ⟨?_, adv.outside⟩
      intro r hr
      cases r <;> first | rfl | exact setup.stride.symm | exact setup.offset.symm |
        exact setup.first.symm | (refine Eq.trans ?_ (adv.keep _ ?_); rfl; decide) |
        exact absurd hr (by decide)
    · exact ⟨_, _, _, jump.trans run, by omega, by omega, by simp,
        pay.toAdvanced, .inr ⟨p, hit, pay⟩⟩

variable {D : Finset Query} {x : Env D (2^25)} {o : Fresh D}
    {keep : BitVec 256 → Set D} {locked : Set D} {n : ℕ} {h : Hash}

/-- Both refreshes reach the same state after one and the same HASH. -/
theorem history_comparison (ready : Ready entry (extend D ∅ x.1) (2^25 - (n+1)) s)
    (read : Visible entry n (refresh keep n x o) h)
    (fixed : Kept locked (seed entry)) (safe : locked ⊆ keep o.1)
    (hn : n < 2^25) (setup : TargetReads s mark o.1)
    (history : ∀ p, pick mark o.1 = some p → HistoryReads s fs) :
    let q := SaltWire.index entry (extend D ∅ x.1) (2^25 - (n+1))
    let u := prefixHash entry n (refresh (fun _ => locked) n x o)
    ∃ t c, TPrefix image h (Eq t) s [q] 1 (101 + ticks o.1 + c) ∧
      TPrefix image u (Eq t) s [q] 1 (101 + ticks o.1 + c) ∧
      c ≤ 322 ∧ (pick mark o.1 = none → c = 2) ∧
      HistoryExit s (2^25 - (n+1)) mark fs o.1 t := by
  obtain ⟨t, pre, full, exit⟩ := target_comparison ready read fixed safe hn setup
  obtain ⟨u, _, c, run, _, cap, cost, out⟩ := pick_history ready (by omega) setup exit history
  exact ⟨u, c, pre.append_steps run, full.append_steps run, cap, cost, out⟩

/-- Bind the concrete exit to the physical job's ordered queries. A skipped digest
uses only the scan query, even when the coordinates matched and the history rejected it.
A paid digest leaves precisely the selected visit's calls in the model. -/
theorem HistoryExit.issued {m : Message} {Out : Type}
    (out : HistoryExit s (2^25 - (n+1)) mark fs o.1 t)
    (read : Visible entry n (refresh keep n x o) h)
    (fixed : Kept (keep o.1) (seed entry)) (loaded : Uniform2752.Loop.Loaded entry m)
    (hn : n < 2^25)
    (visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)) :
    let q := SaltWire.index entry (extend D ∅ x.1) (2^25 - (n+1))
    let tr := issuedOf (jobPhys mark visit) m (baseOf entry h) (2^25) h n fs
    (selectPhys mark fs o.1 = none ∧ t.pc = (if 2^25 - n < limitOf s then 0x1238 else 0x136c) ∧
      tr = [q]) ∨
    ∃ p, selectPhys mark fs o.1 = some p ∧ Paying s t (2^25 - (n+1)) o.1 p ∧
      tr = q :: Uniform2752.Asked.calls h
        (visit (nonce (baseOf entry (extend D ∅ x.1)) (2^25) n) o.1 p) := by
  have calls := read.issued_refresh fixed loaded (by decide) hn (jobPhys mark visit) fs
  rcases out.route with ⟨miss, pc, _⟩ | ⟨p, hit, pay⟩
  · have skip : (jobPhys mark visit).select fs o.1 = none := miss
    rw [skip] at calls
    rw [show 2^25 - (n+1) + 1 = 2^25 - n by omega] at pc
    exact .inl ⟨miss, pc, calls⟩
  · have selected : (jobPhys mark visit).select fs o.1 = some p := hit
    rw [selected] at calls
    exact .inr ⟨p, hit, pay, calls⟩

#print axioms HistoryExit.skip
#print axioms HistoryExit.paying
#print axioms HistoryExit.again
#print axioms HistoryExit.next_reads
#print axioms HistoryExit.preserve
#print axioms HistoryExit.issued
#print axioms pick_history
#print axioms history_comparison
end
end Alias29.U2752.SignerLog.Scan
