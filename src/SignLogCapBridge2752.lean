import SignLogCapLive2752
import SignLogCapState2752

/-!
The two scan invariants of the capped sign image (`docs/reduction/Uniform2754WorkerThreeLogCap2752.md`
§2) side by side.

* `Alias29.U2752.LogCap.ScanAt entry tree h mark fs i j s` (`SignLogCapState2752`) counts the
  absolute index `i` and the paid count `j`, and carries the history-table frame `Both`, the
  caller's data `Carry` and `j ≤ i`.
* `Alias29.U2752.SignerLog.Cap.Live entry h mark inv n k st s` (`SignLogCapLive2752`) counts the
  remaining fuel `n = 2^25 - i` and the free slots `k = 15 - j`, which is the shape the log lane
  (`Live'`, `step'`, `markedSkip'`, the issuance loop) is written against, and carries the answer
  tape and the table invariant `inv`.

Neither carries all the data of the other, so the bridge goes both ways with the missing parts as
explicit hypotheses:

* `Live.scanAt`: `Live` with `Both st.1 s`, `Carry entry tree h mark s` and `15 - k ≤ 2^25 - n`
  gives `ScanAt … st.1 (2^25 - n) (15 - k) s`.
* `LogCap.ScanAt.toLive`: `ScanAt` with the tape and `inv` gives `Live … (2^25 - i) (15 - j) (fs, tape) s`.

Hypotheses: none beyond the arguments. Both directions are satisfied at the start of the scan
(`i = j = 0`, `n = 2^25`, `k = 15`, empty history), where `LogCap.boot_ready` gives `ScanAt` and
the tape condition is vacuous.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.Cap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Alias29.U2752.Signer.Scan (TargetReady Invariant)
open Alias29.U2752.LogCap (ScanAt Carry limit Active)
open Alias29.U2752.SignerLog.Scan (Both)
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

variable {entry tree s : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {n k i j : Nat} {st : St}

theorem bound_eq_limit (j : Nat) : BitVec.ofNat 64 (bound j) = limit j := by
  unfold bound limit
  rw [Nat.mul_comm]

/-- `Cap.Live` with the history frame, the caller's data and `j ≤ i` is worker 8's `ScanAt`. -/
theorem Live.scanAt (l : Live entry h mark inv n k st s) (both : Both st.1 s)
    (carry : Carry entry tree h mark s) (order : 15 - k ≤ 2^25 - n) :
    ScanAt entry tree h mark st.1 (2^25 - n) (15 - k) s := by
  have op := l.open
  have sl := l.slot
  have fu := l.fuel
  have pd := l.paid
  have ln := l.length
  refine ⟨⟨by omega, ?_⟩, order, l.ready.pc, l.ready.header, l.ready.lo, l.ready.hi,
    l.ready.ix, ?_, by omega, by omega, both, l.target, carry⟩
  · unfold bound at op
    have : (15 - k) * 2^21 ≤ 14 * 2^21 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm] at op
    omega
  · rw [l.ready.limit, l.limit, bound_eq_limit]

/-- Worker 8's `ScanAt` with the answer tape and the table invariant is `Cap.Live`. -/
theorem _root_.Alias29.U2752.LogCap.ScanAt.toLive {fs : History Place} {tape : Fin (2^25) → BitVec 256}
    (d : ScanAt entry tree h mark fs i j s)
    (taped : ∀ x : Fin (2^25), x.val < i → tape x = h (SaltWire.index entry h x.val))
    (tables : inv fs (fun p => s.getMem p.val)) :
    Live entry h mark inv (2^25 - i) (15 - j) (fs, tape) s := by
  obtain ⟨hj, hi⟩ := d.live
  have pd := d.paid
  have ln := d.length
  have ii : 2^25 - (2^25 - i) = i := by omega
  have lim : limitOf s = bound j := by unfold limitOf; rw [pd]
  refine ⟨⟨by omega, by omega⟩, by omega, by omega, by simp only; omega, ?_, ?_, ?_, d.target,
    tables⟩
  · rw [ii, show 15 - (15 - j) = j by omega]
    unfold bound
    rw [Nat.mul_comm]
    omega
  · intro x hx
    rw [ii] at hx
    exact taped x hx
  · rw [ii]
    exact ⟨d.pc, d.header, d.lo, d.hi, d.ix, by rw [lim, bound_eq_limit]; exact d.bound⟩

#print axioms Live.scanAt
#print axioms Alias29.U2752.LogCap.ScanAt.toLive

end Alias29.U2752.SignerLog.Cap
