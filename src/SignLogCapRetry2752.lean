import SignLogCapLive2752
import SignLogCapInstalled2752
import SignHistoryRetry
import SignRejectRetry

/-!
The paid-retry join of the capped sign image (`docs/reduction/Uniform2754WorkerThreeLogCap2752.md`
§2) for the log lane's `Cap.Live`, on worker 8's machine lemmas (`SignLogCapSlots2752`,
`SignLogCapResume2752`, `SignLogCapInstalled2752`).

* At `0x1454` the slot test loads 15 (`00f00393`), so the image stops at 15 failed payments.
* At `0x11d8` the resume calls the helper at `0x3bd4` (`jal x3`), which loads the paid count from
  `x2 + 8` and sets `x26 = 2^25 - paid·2^21`, then returns to `0x11dc`. The rest of the resume and
  the restore at `0x1220` are main's.

* `retryTarget`, `atResume`, `resumed`: worker 8's `LogCap` states.
* `slot_steps`, `slot_more`: `LogCap.slot_steps`, `LogCap.slot_more` on `SignerLog.image`.
* `resume_steps`, `retry_steps`: from `0x11cc` (resp. `0x1450`), 33 (resp. 37) steps reach
  `tested (resumed s) j (limitOf s)`, the counter test against the cap of the stored paid count;
  `LogCap.resume_steps` with `guardPC` read as that test.
* `ResumeData`, `ResumeData.live`: main's memory requirement on a continuing retry, with 15
  slots, gives the capped `Cap.Live` when the resumed index is below the cap.

Hypotheses: none beyond the stated premises.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.Cap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest hiding Outside
open Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.Contest.SaltWire.Machine (Header)
open Alias29.U2752.Signer.Scan (Frame Outside TargetReady Invariant restored)
open Alias29.U2752.SignerLog.History (im)
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide

abbrev retryTarget := LogCap.retryTarget
abbrev atResume := LogCap.atResume
abbrev resumed := LogCap.resumed

variable {entry s t : MachineState} {h : Hash} {mark : Mark} {inv : Invariant} {n k j : Nat}
  {st : St}

theorem slot_steps (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0) :
    Steps im s 3 3 (retryTarget s) :=
  LogCap.slot_steps LogCap.installed.slots pc state

theorem slot_more (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (more : (s.getMem 0x18d8).toNat < 15) : Steps im s 4 4 (atResume s) :=
  LogCap.slot_more LogCap.installed.slots pc state more

theorem bound_limit (j : Nat) : BitVec.ofNat 64 (bound j) = LogCap.limit j := by
  unfold bound LogCap.limit
  rw [Nat.mul_comm]

theorem guard_eq {i p : Nat} (small : p < 15) (hp : (s.getMem 0x18d8).toNat = p) :
    LogCap.guardPC i p = (if i < limitOf s then (0x1238 : Word) else 0x136c) := by
  have iff : LogCap.Active i p ↔ i < limitOf s := by
    unfold LogCap.Active limitOf bound
    rw [hp]
    have : p * 2^21 ≤ 14 * 2^21 := Nat.mul_le_mul_right _ (by omega)
    constructor <;> intro x <;> omega
  unfold LogCap.guardPC
  by_cases a : LogCap.Active i p
  · rw [if_pos a, if_pos (iff.mp a)]
  · rw [if_neg a, if_neg (fun x => a (iff.mpr x))]

/-- **The capped resume**: from `0x11cc`, the reloads, the helper, the header rewrite and the
restore reach the counter test with limit `limitOf s`. -/
theorem resume_steps (pc : s.pc = 0x11cc) (state : s.getReg .x2 = 0x18d0)
    (small : (s.getMem 0x18d8).toNat < 15)
    (bnd : j ≤ 2^25) (ix : s.getMem 0x18d0 = BitVec.ofNat 64 j) :
    Steps im s 33 33 (tested (resumed s) j (limitOf s)) := by
  have run := LogCap.resume_steps LogCap.installed pc state bnd small ix rfl
  rw [guard_eq small rfl] at run
  exact run

theorem retry_steps (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (more : (s.getMem 0x18d8).toNat < 15) (bnd : j ≤ 2^25)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 j) :
    Steps im s 37 37 (tested (resumed (atResume s)) j (limitOf s)) := by
  have hm : ∀ p, (atResume s).getMem p = s.getMem p := fun _ => rfl
  have st' : (atResume s).getReg .x2 = 0x18d0 := state
  have run := resume_steps (s := atResume s) rfl st' (by rw [hm]; exact more) bnd
    ((hm _).trans ix)
  have lim : limitOf (atResume s) = limitOf s := congrArg (fun x : Word => bound x.toNat) (hm _)
  rw [lim] at run
  exact (slot_more pc state more).trans run

theorem resumed_mem (s : MachineState) (j L : Nat) (p : Word)
    (hp : p.toNat < 4096 ∨ 4160 ≤ p.toNat) :
    (tested (resumed s) j L).getMem p = s.getMem p := by
  change (Alias29.U2752.Signer.Scan.tested (Alias29.U2752.Signer.Scan.resumed s) 0).getMem p = _
  exact Alias29.U2752.Signer.Scan.resumed_mem s 0 p hp

theorem limitOf_resumed (s : MachineState) (j L : Nat) :
    limitOf (tested (resumed s) j L) = limitOf s :=
  congrArg (fun x : Word => bound x.toNat) (resumed_mem s j L _ (.inr (by decide)))

theorem tested_x26 (s : MachineState) (j L : Nat) :
    (tested s j L).getReg .x26 = s.getReg .x26 := by
  change (restored s).getReg .x26 = _
  rw [restored, Result.toState_getReg]; rfl

structure ResumeData (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (n k : Nat) (st : St) (s : MachineState) : Prop where
  length : st.1.length + k = 15
  tape : ∀ j : Fin (2^25), j.val < 2^25 - n → st.2 j = h (SaltWire.index entry h j.val)
  message : ∀ p ∈ [48,56,64,72], s.getMem p = entry.getMem p
  lo : s.getMem 0x18e0 = (h (SaltWire.seed entry)).extractLsb' 0 64
  hi : s.getMem 0x18e8 = ((h (SaltWire.seed entry)).extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
  table : Alias29.Images.Hot.Table s
  tokens : ∀ x : Uniform2752.Digest.Packet,
    (s.getMem (if x.1.2.2.2.val < 256 then 5000 else 4992)).toNat = (mark x).val
  tables : ∀ m, (∀ p : {p : Word // Outside p}, p.val.toNat < 4096 ∨ 4160 ≤ p.val.toNat →
    m p = s.getMem p.val) → inv st.1 m

theorem ResumeData.live (d : ResumeData entry h mark inv n k st s)
    (state : t.getReg .x2 = 0x18d0) (mem : ∀ p, t.getMem p = s.getMem p)
    (paid : (s.getMem 0x18d8).toNat + k = 15)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (hn : 0 < n ∧ n ≤ 2^25) (hk : 0 < k) (op : 2^25 - n < bound (15 - k)) :
    Live entry h mark inv n k st (tested (resumed t) (2^25 - n) (limitOf t)) := by
  have keep (p : Word) (hp : p.toNat < 4096 ∨ 4160 ≤ p.toNat) :=
    (resumed_mem t (2^25 - n) (limitOf t) p hp).trans (mem p)
  have paidT : (t.getMem 0x18d8).toNat = 15 - k := by rw [mem]; omega
  have lim : limitOf t = bound (15 - k) := by unfold limitOf; rw [paidT]
  refine ⟨hn, hk, ?_, d.length, op, d.tape,
    ⟨if_pos (by rw [lim]; exact op), ?_, ?_, ?_, ?_, ?_⟩,
    ⟨state, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, d.tables _ (fun p hp => keep _ hp)⟩
  · rw [keep _ (by decide)]; exact paid
  · have msg (p : Word) (hp : p ∈ [48,56,64,72]) := (mem p).trans (d.message p hp)
    exact ⟨rfl, msg 48 (by decide), msg 56 (by decide), msg 64 (by decide), msg 72 (by decide), rfl⟩
  · change t.getMem (t.getReg .x2 + 16) = _
    rw [state, show (0x18d0 : Word) + 16 = 0x18e0 from rfl, mem]
    exact d.lo
  · change t.getMem (t.getReg .x2 + 24) = _
    rw [state, show (0x18d0 : Word) + 24 = 0x18e8 from rfl, mem]
    exact d.hi
  · change t.getMem (t.getReg .x2) = _
    rw [state, mem, ix]
  · rw [tested_x26, limitOf_resumed, lim, bound_limit]
    exact LogCap.returned_limit (s := LogCap.called t) state paidT (by omega)
  · intro i hi
    refine Eq.trans ?_ (d.table i hi)
    unfold MachineState.getWord32
    rw [keep]
    right
    rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16736256+4*i < 2^64)]
    omega
  · intro x
    rw [keep _ (by split <;> decide)]
    exact d.tokens x

#print axioms slot_steps
#print axioms slot_more
#print axioms guard_eq
#print axioms resume_steps
#print axioms retry_steps
#print axioms resumed_mem
#print axioms ResumeData.live

end Alias29.U2752.SignerLog.Cap
