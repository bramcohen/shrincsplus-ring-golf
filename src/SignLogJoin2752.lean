import SignHistoryRetry
import SignLogPaid2752
import SignLogCapRetry2752

/-! The retry join at 0x1450 on the capped failure-log signer
(`docs/reduction/Uniform2754WorkerThreeLogCap2752.md` §2). The paid-slot test against 15 comes
first. A continuing retry resumes through the cap helper at `0x3bd4` and continues only while the
advanced index is below the cap of the incremented paid count (`SignLogCapRetry2752`). Only a
continuing retry needs the saved state and history. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan (Invariant Saved RetryWord savedHistory saved_iff)
open Alias29.U2752.SignerLog.Cap (Live ResumeData tested resumed atResume retryTarget limitOf
  bound resumed_mem)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Keys (LogInv)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {j n k : Nat} {st : St} {p : Place} {f : Stage}

/-- Check PAID before reading the saved counter or restoring the packet. -/
theorem slot_steps' (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0) :
    Steps im s 3 3 (retryTarget s) :=
  Alias29.U2752.SignerLog.Cap.slot_steps pc state

/-- With a slot left, resume and restore reach the shared salt test against the cap. -/
theorem retry_steps' (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (more : (s.getMem 0x18d8).toNat < 15) (bound : j ≤ 2^25)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 j) :
    Steps im s 37 37 (tested (resumed (atResume s)) j (limitOf s)) :=
  Alias29.U2752.SignerLog.Cap.retry_steps pc state more bound ix

def retryBound (n k : Nat) : Nat :=
  if 0 < k then (if 2^25 - n < bound (15 - k) then 37 else 40) else 6

/-- No HASH on any path. The last paid slot needs no index, and a retry at the cap needs no live
data or history. A continuing retry preserves the log. -/
theorem retry_segment' (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (paid : (s.getMem 0x18d8).toNat + k = 15)
    (ix : 0 < k → s.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (data : 0 < k → 2^25 - n < bound (15 - k) →
      n ≤ 2^25 ∧ ResumeData entry h mark inv n k st s ∧ LogInv st.1 s) :
    FixedSegment im h (after' entry h mark inv n k (.retry st)) s 0 (retryBound n k) := by
  unfold retryBound
  have lim : limitOf s = bound (15 - k) := by
    unfold limitOf
    rw [show (s.getMem 0x18d8).toNat = 15 - k by omega]
  by_cases hk : 0 < k
  · rw [if_pos hk]
    have run := retry_steps' pc state (by omega) (Nat.sub_le _ _) (ix hk)
    by_cases hn : 2^25 - n < bound (15 - k)
    · rw [if_pos hn]
      obtain ⟨upper,d,log⟩ := data hk hn
      have cap := Alias29.U2752.SignerLog.Cap.bound_le (15 - k)
      have logt : LogInv st.1 (tested (resumed (atResume s)) (2^25 - n) (limitOf s)) := by
        apply log.frame
        intro i hi
        apply resumed_mem (atResume s)
        right
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      exact .steps run (.next ⟨d.live state (fun _ => rfl) paid (ix hk) ⟨by omega, upper⟩ hk hn,
        logt⟩)
    · rw [if_neg hn]
      have done : (tested (resumed (atResume s)) (2^25 - n) (limitOf s)).pc = 0x136c :=
        if_neg (by rw [lim]; exact hn)
      refine .steps (o := 3) run ?_
      exact (reject' (h := h) done).bind (b' := 0) (o' := 0) (fun _ no => no.elim)
  · rw [if_neg hk]
    have done : (retryTarget s).pc = 0x136c := if_neg (by omega)
    refine .steps (o := 3) (slot_steps' pc state) ?_
    exact (reject' (h := h) done).bind (b' := 0) (o' := 0) (fun _ no => no.elim)

/-- Recover the next scan from a paid failure with both updated history
representations and the surviving words of the original scan. -/
theorem Live'.retryJoin (live : Live' entry h mark (savedHistory entry h) (n+1) (k+1) st s)
    (pc : t.pc = 0x1450) (state : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 15)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a → t.getMem a = s.getMem a)
    (ok : Alias29.U2752.Signer.Scan.Bitmap.inv ((p,f)::st.1) (Alias29.U2752.Signer.Scan.Bitmap.mem t)) (log : LogInv ((p,f)::st.1) t) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece im h (after' entry h mark (savedHistory entry h) n k (.retry next)) t 0 := by
  intro a next
  refine ⟨_,retry_segment' pc state paid ix ?_⟩
  intro _ _
  have bound := live.1.fuel.2
  have d : Saved entry h t := (saved_iff.mp live.1.tables).1.keep keep
  refine ⟨by omega, ⟨?_, ?_, d.message, d.lo, d.hi, ?_, ?_, ?_⟩, log⟩
  · change ((p,f)::st.1).length + k = 15
    rw [List.length_cons]
    have := live.1.length
    omega
  · intro i hi
    change Function.update st.2 (Refresh.pos (2^25) n) a i = _
    by_cases same : i = Refresh.pos (2^25) n
    · rw [same, Function.update_self]
      rfl
    · rw [Function.update_of_ne same]
      have ne : i.val ≠ 2^25 - (n+1) := fun e => same (Fin.ext e)
      exact live.1.tape i (by omega)
  · intro i hi
    refine Eq.trans ?_ (live.1.target.table i hi)
    unfold MachineState.getWord32
    rw [keep _ (.inr ?_)]
    rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16736256+4*i < 2^64)]
    omega
  · intro x
    rw [keep _ (.inl (by split <;> decide))]
    exact live.1.target.tokens x
  · intro m eq
    exact ⟨t,d,ok,eq⟩

#print axioms slot_steps'
#print axioms retry_steps'
#print axioms retry_segment'
#print axioms Live'.retryJoin
end Alias29.U2752.SignerLog.Scan
