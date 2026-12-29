import SignHistoryRetry
import SignLogPaid2752

/-! The retry join at 0x1450 on the failure-log signer. The paid-slot test
comes first. Only a continuing retry needs the saved state and history. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Keys (LogInv)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {j n k : Nat} {st : St} {p : Place} {f : Stage}

private theorem retry_at' : CodeAt im 0x1450 retryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem resume_at' : CodeAt im 0x11cc resumeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- Check PAID before reading the saved counter or restoring the packet. -/
theorem slot_steps' (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0) :
    Steps im s 3 3 (retryTarget s) := by
  have ok : slots.res.obligs s := by
    change accessValid (s.getReg .x2 + 8) 8 = true
    rw [state]
    decide
  have run : Steps im s 2 2 (loadedPaid s) := symRun_sound slots retry_at' s pc ok
  let v := loadedPaid s
  have op : fetch im v = some (.base (.BGEU .x6 .x7 (BitVec.ofInt 13 (-236)))) :=
    (CodeAt.fetch_at retry_at' 2 _ rfl v rfl).trans rfl
  have lt : (v.getReg .x6).ult (v.getReg .x7) = true ↔ (s.getMem 0x18d8).toNat < 26 := by
    change (s.getMem (s.getReg .x2 + 8)).ult 26 = true ↔ _
    rw [state, BitVec.ult, decide_eq_true_eq]
    rfl
  have step : ordinaryStep v (.base (.BGEU .x6 .x7 (BitVec.ofInt 13 (-236)))) =
      some (retryTarget s) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, lt,
      show v.pc = 0x1458 from rfl, retryTarget]
    by_cases more : (s.getMem 0x18d8).toNat < 26
    · rw [if_neg (not_not.mpr more), if_pos more]; rfl
    · rw [if_pos more, if_neg more]; rfl
  exact run.trans (.step op step (.refl _))

private theorem slot_more' (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (more : (s.getMem 0x18d8).toNat < 26) : Steps im s 4 4 (atResume s) := by
  let v := retryTarget s
  have vp : v.pc = 0x145c := if_pos more
  have jump : fetch im v = some (.base (.JAL .x0 (BitVec.ofInt 21 (-656)))) :=
    (CodeAt.fetch_at retry_at' 3 _ rfl v vp).trans rfl
  have step : ordinaryStep v (.base (.JAL .x0 (BitVec.ofInt 21 (-656)))) =
      some (v.setPC (v.pc + signExtend21 (BitVec.ofInt 21 (-656)))) := rfl
  rw [vp] at step
  exact (slot_steps' pc state).trans (.step jump step (.refl _))

/-- With a slot left, resume and restore reach the shared salt test. -/
theorem retry_steps' (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (more : (s.getMem 0x18d8).toNat < 26) (bound : j ≤ 2^25)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 j) :
    Steps im s 32 32 (tested (resumed (atResume s)) j) := by
  let v := atResume s
  have ok : resume.res.obligs v := by
    change accessValid (v.getReg .x2 + 0) 8 = true ∧
      accessValid (v.getReg .x2 + 24) 8 = true ∧ accessValid (v.getReg .x2 + 16) 8 = true
    rw [show v.getReg .x2 = 0x18d0 from state]
    decide
  have run : Steps im v 21 21 (resumed v) := symRun_sound resume resume_at' v rfl ok
  have counter : (resumed v).getReg .x25 = BitVec.ofNat 64 j := by
    change s.getMem (s.getReg .x2) = _
    rw [state, ix]
  exact (slot_more' pc state more).trans (run.trans (restore_steps' rfl bound counter rfl))

def retryBound (n k : Nat) : Nat := if 0 < k then (if 0 < n then 32 else 35) else 6

/-- No HASH on any path. The last paid slot needs no index, and the last
salt needs no live data or history. A continuing retry preserves the log. -/
theorem retry_segment' (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (paid : (s.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → s.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (data : 0 < k → 0 < n → n ≤ 2^25 ∧ ResumeData entry h mark inv n k st s ∧ LogInv st.1 s) :
    FixedSegment im h (after' entry h mark inv n k (.retry st)) s 0 (retryBound n k) := by
  unfold retryBound
  by_cases hk : 0 < k
  · rw [if_pos hk]
    have run := retry_steps' pc state (by omega) (Nat.sub_le _ _) (ix hk)
    by_cases hn : 0 < n
    · rw [if_pos hn]
      obtain ⟨upper,d,log⟩ := data hk hn
      have logt : LogInv st.1 (tested (resumed (atResume s)) (2^25 - n)) := by
        apply log.frame
        intro i hi
        apply resumed_mem (atResume s)
        right
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      exact .steps run (.next ⟨d.live state (fun _ => rfl) paid (ix hk) ⟨hn,upper⟩ hk, logt⟩)
    · rw [if_neg hn]
      have done : (tested (resumed (atResume s)) (2^25 - n)).pc = 0x136c := if_neg (by omega)
      refine .steps (o := 3) run ?_
      exact (reject' (h := h) done).bind (b' := 0) (o' := 0) (fun _ no => no.elim)
  · rw [if_neg hk]
    have done : (retryTarget s).pc = 0x136c := if_neg (by omega)
    refine .steps (o := 3) (slot_steps' pc state) ?_
    exact (reject' (h := h) done).bind (b' := 0) (o' := 0) (fun _ no => no.elim)

/-- At the retry join a continuing scan may carry an invariant stronger
than savedHistory. Only that branch must establish the extra memory facts. -/
theorem Live'.retryJoinWith (live : Live' entry h mark (savedHistory entry h) (n+1) (k+1) st s)
    (pc : t.pc = 0x1450) (state : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a → t.getMem a = s.getMem a)
    (ok : Bitmap.inv ((p,f)::st.1) (Bitmap.mem t)) (log : LogInv ((p,f)::st.1) t)
    (restore : 0 < k → 0 < n → ∀ m, savedHistory entry h ((p,f)::st.1) m →
      (∀ a : {a : Word // Outside a}, a.val.toNat < 4096 ∨ 4160 ≤ a.val.toNat →
        m a = t.getMem a.val) → inv ((p,f)::st.1) m) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    FixedSegment im h (after' entry h mark inv n k (.retry next)) t 0 (retryBound n k) := by
  intro a next
  refine retry_segment' pc state paid ix ?_
  intro hk hn
  have bound := live.1.fuel.2
  have d : Saved entry h t := (saved_iff.mp live.1.tables).1.keep keep
  refine ⟨by omega, ⟨?_, ?_, d.message, d.lo, d.hi, ?_, ?_, ?_⟩, log⟩
  · change ((p,f)::st.1).length + k = 26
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
    exact restore hk hn m ⟨t,d,ok,eq⟩ eq

/-- Recover the next scan from a paid failure with both updated history
representations and the surviving words of the original scan. -/
theorem Live'.retryJoin (live : Live' entry h mark (savedHistory entry h) (n+1) (k+1) st s)
    (pc : t.pc = 0x1450) (state : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a → t.getMem a = s.getMem a)
    (ok : Bitmap.inv ((p,f)::st.1) (Bitmap.mem t)) (log : LogInv ((p,f)::st.1) t) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece im h (after' entry h mark (savedHistory entry h) n k (.retry next)) t 0 :=
  ⟨_,live.retryJoinWith pc state paid ix keep ok log (fun _ _ _ d _ => d)⟩

#print axioms slot_steps'
#print axioms retry_steps'
#print axioms retry_segment'
#print axioms Live'.retryJoinWith
#print axioms Live'.retryJoin
end Alias29.U2752.SignerLog.Scan
