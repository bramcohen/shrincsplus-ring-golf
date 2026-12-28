import SignLogScan2752
import SignLogRoute2752
import SignGateTrace

/-!
The skip successor when the pick is `none`, on `SignerLog.image` (the referee's L201 gap:
`live_history'` covers only `pick = some`).

* `exit_at'`: main's six exit words at `0x1360` are installed on the redesign image.
* `skip'`: main's `Ready.skip` on the redesign image. From the unmatched branch at `0x1364` the
  counter increment and the budget test reach `advance t i`, the next scan at `0x1238`, or the
  shared reject at `0x136c` on the last digest.
* `skip_none'`: the pick-`none` successor. Starting from the state `t` after the scan (`0x1364`,
  `Frame s t`, reply memory), two steps reach `advance t i`. The memory is that of `t`, so the
  failed history `fs` keeps `LogInv` and the bitmap invariant, the history is unchanged, and the
  counter is `i + 1`. `select' mark fs a = none` there, since the pick is `none`.

* `tskip'`: main's `Ready.tskip` on the redesign image, with the scan route of
  `SignLogRoute2752`. From `Ready`, `TargetReady` and a pick-`none` answer, the scan HASH and two
  more steps reach `advance t i` in `103 + ticks a` cycles. Main's `TFixed` charge is unchanged, and
  `LogInv` and the bitmap invariant of the failed history `fs` hold there.
* `jump'`, `scan_history'`: the matched branch. From the reply state, `route`, the jump at `0x1360`
  and `history'` reach `restore_target` with `select' = none`, or main's `Paying` with
  `select' = some place`. The scan hypothesis on `t` is gone.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan (Ready Frame reply reply_frame Outside advance exitCode)
open Alias29.U2752.SignerLog.History (im select')
open Alias29.U2752.SignerLog.Keys (LogInv)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local irreducible] Alias29.Contest.SaltWire.index Alias29.Contest.SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {i : ℕ} {mark : Mark} {a : BitVec 256}
  {fs : History Place}

theorem exit_at' : CodeAt im 0x1360 exitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- **`Ready.skip` on the redesign image.** -/
theorem skip' (ready : Ready entry h i s) (live : i < 2^25) (pc : t.pc = 0x1364) (f : Frame s t) :
    Steps im t 2 2 (advance t i) := by
  let v := execInstrBr t (.ADDI .x25 .x25 1)
  have plus : fetch im t = some (.base (.ADDI .x25 .x25 1)) :=
    (CodeAt.fetch_at exit_at' 1 _ rfl t pc).trans rfl
  have vp : v.pc = 0x1368 := congrArg (· + 4) pc
  have op : fetch im v = some (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) :=
    (CodeAt.fetch_at exit_at' 2 _ rfl v vp).trans rfl
  have val : t.getReg .x25 + 1 = BitVec.ofNat 64 (i+1) := by
    rw [f.regs _ (by decide), ready.ix, BitVec.ofNat_add]
    rfl
  have inc : v.getReg .x25 = BitVec.ofNat 64 (i+1) := val
  have bound : v.getReg .x26 = 2^25 := (f.regs _ (by decide)).trans ready.limit
  have step : ordinaryStep v (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) =
      some (advance t i) := by
    by_cases go : i+1 < 2^25
    · have lt : (v.getReg .x25).ult (v.getReg .x26) = true := by
        rw [BitVec.ult, decide_eq_true_eq, inc, bound, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i+1 < 2^64)]
        exact go
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, lt, vp,
        advance, if_pos go, ← val]
      rfl
    · have lt : (v.getReg .x25).ult (v.getReg .x26) = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, inc, bound, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i+1 < 2^64)]
        exact go
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, lt, vp,
        advance, if_neg go, ← val]
      rfl
  exact .step plus rfl (.step op step (.refl _))

/-- **The pick-`none` successor.** -/
theorem skip_none' (ready : Ready entry h i s)
    (ok : Alias29.U2752.Signer.Scan.Bitmap.inv fs (Alias29.U2752.Signer.Scan.Bitmap.mem s))
    (log : LogInv fs s) (miss : Uniform2752.Digest.pick mark a = none) (live : i < 2^25)
    (pc : t.pc = 0x1364)
    (f : Frame s t) (mem : ∀ p, t.getMem p = (reply s a).getMem p) :
    Steps im t 2 2 (advance t i) ∧ select' mark fs a = none ∧
      Alias29.U2752.Signer.Scan.Bitmap.inv fs (Alias29.U2752.Signer.Scan.Bitmap.mem (advance t i)) ∧
      LogInv fs (advance t i) ∧ (advance t i).getReg .x25 = BitVec.ofNat 64 (i+1) ∧
      (∀ p, (advance t i).getMem p = t.getMem p) := by
  have same : ∀ p, Outside p → (advance t i).getMem p = s.getMem p := fun p hp => by
    change t.getMem p = _
    rw [mem p]
    exact (reply_frame s a).mem p hp
  refine ⟨skip' ready live pc f, ?_, ?_, ?_, rfl, fun _ => rfl⟩
  · unfold select'
    rw [miss]
    rfl
  · exact Alias29.U2752.Signer.Scan.Bitmap.preserve ok (fun p hp => same p hp.outside)
  · exact Alias29.U2752.SignerLog.Keys.LogInv.frame log (fun j hj => same _ (log_outside j hj))

/-- **`Ready.tskip` on the redesign image.** -/
theorem tskip' (r : Ready entry h i s)
    (target : Alias29.U2752.Signer.Scan.TargetReady s mark)
    (ok : Alias29.U2752.Signer.Scan.Bitmap.inv fs (Alias29.U2752.Signer.Scan.Bitmap.mem s))
    (log : LogInv fs s)
    (miss : Uniform2752.Digest.pick mark (h (Alias29.Contest.SaltWire.index entry h i)) = none)
    (live : i < 2^25) :
    ∃ t, Frame s t ∧
      (∀ p, t.getMem p = (reply s (h (Alias29.Contest.SaltWire.index entry h i))).getMem p) ∧
      Alias29.U2752.Signer.Scan.TFixed im h (Eq (advance t i)) s
        [Alias29.Contest.SaltWire.index entry h i] 1
        (103 + DigestGate.ticks (h (Alias29.Contest.SaltWire.index entry h i))) ∧
      select' mark fs (h (Alias29.Contest.SaltWire.index entry h i)) = none ∧
      Alias29.U2752.Signer.Scan.Bitmap.inv fs (Alias29.U2752.Signer.Scan.Bitmap.mem (advance t i)) ∧
      LogInv fs (advance t i) := by
  let a := h (Alias29.Contest.SaltWire.index entry h i)
  obtain ⟨u, tail, pc, f, mem⟩ := Alias29.U2752.Signer.Scan.Log.route r target a
  obtain ⟨prep, at', one, _⟩ := Alias29.U2752.Signer.Scan.Log.call r
  have upc : u.pc = 0x1364 := by
    rw [pc, DigestGate.nextPC, miss]
    rfl
  obtain ⟨sk, sel, inv', log', _, _⟩ := skip_none' r ok log miss live upc f mem
  refine ⟨u, f, mem, ?_, sel, inv', log'⟩
  have hq : Alias29.U2752.Signer.Scan.TFixed im h (Eq (advance u i)) (Alias29.U2752.Signer.Scan.atHash s)
      [Alias29.Contest.SaltWire.index entry h i]
      ((Alias29.Contest.SaltWire.index entry h i).blocks + 0)
      ((89 + DigestGate.ticks a) + (2 + 0)) :=
    .hash at' (.steps tail (.steps sk (.next rfl)))
  rw [one] at hq
  show Alias29.U2752.Signer.Scan.TFixed im h (Eq (advance u i)) s _ 1 (103 + DigestGate.ticks a)
  rw [show 103 + DigestGate.ticks a = 12 + ((89 + DigestGate.ticks a) + (2 + 0)) by omega]
  exact .steps prep hq

theorem jump' (pc : t.pc = 0x1360) : Steps im t 1 1 (t.setPC 0x1378) := by
  have op : fetch im t = some (.base (.JAL .x0 24)) :=
    (CodeAt.fetch_at exit_at' 0 _ rfl t pc).trans rfl
  have step : ordinaryStep t (.base (.JAL .x0 24)) =
      some (t.setPC (t.pc + signExtend21 24)) := rfl
  rw [pc] at step
  exact .step op step (.refl _)

/-- **The matched branch from the reply state.** -/
theorem scan_history' {place : Place} (ready : Ready entry h i s)
    (target : Alias29.U2752.Signer.Scan.TargetReady s mark)
    (ok : Alias29.U2752.Signer.Scan.Bitmap.inv fs (Alias29.U2752.Signer.Scan.Bitmap.mem s))
    (lim : Alias29.U2752.Signer.Scan.Coordinates.Limits s) (log : LogInv fs s)
    (picked : Uniform2752.Digest.pick mark a = some place) :
    ∃ j d u, Steps im (reply s a) j d u ∧ j ≤ d ∧ d ≤ 404 + DigestGate.ticks a ∧
      ((select' mark fs a = none ∧ u.pc = 0x1220 ∧ Alias29.U2752.Signer.Scan.Advanced s u i a) ∨
       (select' mark fs a = some place ∧ Alias29.U2752.Signer.Scan.Paying s u i a place)) := by
  obtain ⟨u, tail, pc, f, mem⟩ := Alias29.U2752.Signer.Scan.Log.route ready target a
  have upc : u.pc = 0x1360 := by
    rw [pc, DigestGate.nextPC, picked]
    rfl
  obtain ⟨j, d, w, run, le, cap, out⟩ :=
    history' ready ok lim log picked (t := u.setPC 0x1378) rfl (f.setPC _) (fun p => mem p)
  exact ⟨_, _, w, (tail.trans (jump' upc)).trans run, by omega, by omega, out⟩

#print axioms exit_at'
#print axioms jump'
#print axioms scan_history'
#print axioms tskip'
#print axioms skip'
#print axioms skip_none'

end Alias29.U2752.SignerLog.Scan
