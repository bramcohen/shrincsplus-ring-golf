import SignLogCapLive2752
import SignHistoryRetry
import SignRejectRetry

/-!
The paid-retry join of the capped sign image (`docs/reduction/Uniform2754WorkerThreeLogCap2752.md`
§2): main's `SignRejectRetry` and the log lane's `SignLogJoin2752` on `im` with the two changes
of the cap.

* At `0x1454` the slot test loads 15 (`00f00393`), so the image stops at 15 failed payments.
* At `0x11d8` the resume calls the helper at `0x3bd4` (`jal x3`), which loads the paid count from
  `x2 + 8` and sets `x26 = 2^25 - paid·2^21`, then returns to `0x11dc`. The rest of the resume and
  the restore at `0x1220` are main's.

* `slot_steps`, `slot_more`: the slot test against 15.
* `resume_steps`, `retry_steps`: from `0x11cc` (resp. `0x1450`), 33 (resp. 37) steps reach the
  counter test at `0x1368` with limit `limitOf s`, the cap of the incremented paid count.
* `ResumeData`, `ResumeData.live`: main's memory requirement on a continuing retry, with 15
  slots, gives the capped `Cap.Live` when the resumed index is below the cap.
* `retry_segment`: no HASH on any path; a continuing retry keeps `LogInv`.
* `Live'.retryJoin`: the log lane's retry join on the capped `Live`.

Hypotheses: none beyond the stated premises.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.Cap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest hiding Outside
open Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.Contest.SaltWire.Machine (Header)
open Alias29.U2752.Signer.Scan (Frame Outside TargetReady Invariant Bitmap Saved RetryWord
  savedHistory saved_iff halt)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Keys (LogInv)
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide

def retryCode : List (BitVec 32) := [0x00813303, 0x00f00393, 0xf0737ae3, 0xd71ff06f]
def headCode : List (BitVec 32) := [0x01013403, 0x01813483, 0x00013c83, 0x1fd021ef]
def helperCode : List (BitVec 32) := [0x00816203, 0x02000d37, 0x01521213, 0x404d0d33, 0x00018067]
def tailCode : List (BitVec 32) :=
  [0x00ff61b7, 0x00001237, 0x49120213, 0x01d00d93, 0x00668fb7, 0x000012b7, 0x00300313, 0x0062b023,
   0x03003303, 0x0062bc23, 0x03803303, 0x0262b023, 0x04003303, 0x0262b423, 0x04803303, 0x0262b823,
   0x0202bc23]

theorem retry_at : CodeAt im 0x1450 retryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem head_at : CodeAt im 0x11cc headCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem helper_at : CodeAt im 0x3bd4 helperCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tail_at : CodeAt im 0x11dc tailCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

shrincs_block slots := symRun {} retryCode 0x1450 2
shrincs_block head := symRun {} headCode 0x11cc 4
shrincs_block helper := symRun {} helperCode 0x3bd4 5
shrincs_block tail := symRun {} tailCode 0x11dc 17

def loadedPaid (s : MachineState) := slots.res.toState s
def headed (s : MachineState) := head.res.toState s
def capped (s : MachineState) := helper.res.toState (headed s)
def resumed (s : MachineState) := tail.res.toState (capped s)

variable {s t entry : MachineState} {j n k : Nat} {h : Hash}
  {mark : Mark} {inv : Invariant} {st : St} {p : Place} {f : Stage}

def retryTarget (s : MachineState) :=
  (loadedPaid s).setPC (if (s.getMem 0x18d8).toNat < 15 then 0x145c else 0x136c)

/-- The slot test against 15 failed payments. -/
theorem slot_steps (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0) :
    Steps im s 3 3 (retryTarget s) := by
  have ok : slots.res.obligs s := by
    change accessValid (s.getReg .x2 + 8) 8 = true
    rw [state]
    decide
  have run : Steps im s 2 2 (loadedPaid s) := symRun_sound slots retry_at s pc ok
  let v := loadedPaid s
  have op : fetch im v = some (.base (.BGEU .x6 .x7 (BitVec.ofInt 13 (-236)))) :=
    (CodeAt.fetch_at retry_at 2 _ rfl v rfl).trans rfl
  have lt : (v.getReg .x6).ult (v.getReg .x7) = true ↔ (s.getMem 0x18d8).toNat < 15 := by
    change (s.getMem (s.getReg .x2 + 8)).ult 15 = true ↔ _
    rw [state, BitVec.ult, decide_eq_true_eq]
    rfl
  have step : ordinaryStep v (.base (.BGEU .x6 .x7 (BitVec.ofInt 13 (-236)))) =
      some (retryTarget s) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, lt,
      show v.pc = 0x1458 from rfl, retryTarget]
    by_cases more : (s.getMem 0x18d8).toNat < 15
    · rw [if_neg (not_not.mpr more), if_pos more]; rfl
    · rw [if_pos more, if_neg more]; rfl
  exact run.trans (.step op step (.refl _))

def atResume (s : MachineState) := (loadedPaid s).setPC 0x11cc

theorem slot_more (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (more : (s.getMem 0x18d8).toNat < 15) : Steps im s 4 4 (atResume s) := by
  let v := retryTarget s
  have vp : v.pc = 0x145c := if_pos more
  have jump : fetch im v = some (.base (.JAL .x0 (BitVec.ofInt 21 (-656)))) :=
    (CodeAt.fetch_at retry_at 3 _ rfl v vp).trans rfl
  have step : ordinaryStep v (.base (.JAL .x0 (BitVec.ofInt 21 (-656)))) =
      some (v.setPC (v.pc + signExtend21 (BitVec.ofInt 21 (-656)))) := rfl
  rw [vp] at step
  exact (slot_steps pc state).trans (.step jump step (.refl _))

theorem headed_mem (s : MachineState) (a : Word) : (headed s).getMem a = s.getMem a := rfl
theorem capped_mem (s : MachineState) (a : Word) : (capped s).getMem a = s.getMem a := rfl

theorem headed_x2 (s : MachineState) : (headed s).getReg .x2 = s.getReg .x2 := by
  rw [headed, Result.toState_getReg]; rfl

theorem capped_x2 (s : MachineState) : (capped s).getReg .x2 = s.getReg .x2 := by
  rw [capped, Result.toState_getReg]
  exact headed_x2 s

theorem low_word (w : Word) (small : w.toNat < 15) : (extractWord32 w 0).zeroExtend 64 = w := by
  apply BitVec.eq_of_toNat_eq
  unfold extractWord32
  simp
  omega

theorem cap_value (w : Word) (small : w.toNat < 15) :
    (0x2000000 : Word) - (w <<< ((21#64).toNat % 64)) = BitVec.ofNat 64 (bound w.toNat) := by
  rw [show (21#64).toNat % 64 = 21 from rfl]
  apply BitVec.eq_of_toNat_eq
  have hs : (w <<< 21).toNat = w.toNat * 2^21 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
  unfold bound
  have c : (0x2000000 : Word).toNat = 2^25 := rfl
  rw [c]
  omega

theorem helper_x26 (v : MachineState) :
    (helper.res.toState v).getReg .x26 =
      0x2000000 - (((extractWord32 (v.getMem (v.getReg .x2 + 8)) 0).zeroExtend 64) <<<
        ((21#64).toNat % 64)) := by
  rw [Result.toState_getReg]
  rfl

theorem capped_x26 (state : s.getReg .x2 = 0x18d0) (small : (s.getMem 0x18d8).toNat < 15) :
    (capped s).getReg .x26 = BitVec.ofNat 64 (limitOf s) := by
  rw [capped, helper_x26, headed_x2, headed_mem, state,
    show (0x18d0 : Word) + 8 = 0x18d8 from rfl, low_word _ small, cap_value _ small]
  rfl

theorem capped_pc (s : MachineState) : (capped s).pc = 0x11dc := by
  rw [capped, Result.toState_pc]
  change (headed s).getReg .x3 &&& (18446744073709551614#64) = _
  rw [headed, Result.toState_getReg]
  rfl

theorem resumed_x26 (s : MachineState) : (resumed s).getReg .x26 = (capped s).getReg .x26 := by
  rw [resumed, Result.toState_getReg]; rfl

theorem resumed_x25 (s : MachineState) :
    (resumed s).getReg .x25 = s.getMem (s.getReg .x2) := by
  rw [resumed, Result.toState_getReg]
  change (capped s).getReg .x25 = _
  rw [capped, Result.toState_getReg]
  change (headed s).getReg .x25 = _
  rw [headed, Result.toState_getReg]
  rfl

theorem resumed_pc (s : MachineState) : (resumed s).pc = 0x1220 := rfl

/-- **The capped resume**: from `0x11cc`, the reloads, the helper, the header rewrite and the
restore reach the counter test with limit `limitOf s`. -/
theorem resume_steps (pc : s.pc = 0x11cc) (state : s.getReg .x2 = 0x18d0)
    (small : (s.getMem 0x18d8).toNat < 15)
    (bnd : j ≤ 2^25) (ix : s.getMem 0x18d0 = BitVec.ofNat 64 j) :
    Steps im s 33 33 (tested (resumed s) j (limitOf s)) := by
  have ok1 : head.res.obligs s := by
    change accessValid (s.getReg .x2 + 0) 8 = true ∧
      accessValid (s.getReg .x2 + 24) 8 = true ∧ accessValid (s.getReg .x2 + 16) 8 = true
    rw [state]; decide
  have r1 : Steps im s 4 4 (headed s) := symRun_sound head head_at s pc ok1
  have hpc : (headed s).pc = 0x3bd4 := rfl
  have ok2 : helper.res.obligs (headed s) := by
    change (headed s).getReg .x2 % 8 = 0 ∧ accessValid ((headed s).getReg .x2 + 8) 4 = true
    rw [headed_x2, state]; decide
  have r2 : Steps im (headed s) 5 5 (capped s) := symRun_sound helper helper_at _ hpc ok2
  have ok3 : tail.res.obligs (capped s) := True.intro
  have r3 : Steps im (capped s) 17 17 (resumed s) := symRun_sound tail tail_at _ (capped_pc s) ok3
  have counter : (resumed s).getReg .x25 = BitVec.ofNat 64 j := by
    rw [resumed_x25, state, ix]
  have limit : (resumed s).getReg .x26 = BitVec.ofNat 64 (limitOf s) := by
    rw [resumed_x26, capped_x26 state small]
  exact r1.trans (r2.trans (r3.trans (restore_steps (resumed_pc s) bnd (bound_le _) counter limit)))

theorem retry_steps (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (more : (s.getMem 0x18d8).toNat < 15) (bnd : j ≤ 2^25)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 j) :
    Steps im s 37 37 (tested (resumed (atResume s)) j (limitOf s)) := by
  have st' : (atResume s).getReg .x2 = 0x18d0 := state
  have run := resume_steps (s := atResume s) rfl st' more bnd ix
  exact (slot_more pc state more).trans run

theorem resumed_mem (s : MachineState) (j L : Nat) (p : Word)
    (hp : p.toNat < 4096 ∨ 4160 ≤ p.toNat) :
    (tested (resumed s) j L).getMem p = s.getMem p := by
  change memEval (capped s) tail.res.st.mem p = _
  rw [memEval_frame]
  · rfl
  simp only [tail.res, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
    simp only [Addr.eval] at hp <;> exact absurd hp (by decide)

theorem limitOf_resumed (s : MachineState) (j L : Nat) :
    limitOf (tested (resumed s) j L) = limitOf s := by
  unfold limitOf
  rw [resumed_mem s j L _ (.inr (by decide))]

theorem tested_x26 (s : MachineState) (j L : Nat) :
    (tested s j L).getReg .x26 = s.getReg .x26 := by
  change (restored s).getReg .x26 = _
  rw [restored, Result.toState_getReg]; rfl

theorem tested_x25 (s : MachineState) (j L : Nat) :
    (tested s j L).getReg .x25 = s.getReg .x25 := by
  change (restored s).getReg .x25 = _
  rw [restored, Result.toState_getReg]; rfl

theorem resumed_x8 (s : MachineState) :
    (resumed s).getReg .x8 = s.getMem (s.getReg .x2 + 16) := by
  rw [resumed, Result.toState_getReg]
  change (capped s).getReg .x8 = _
  rw [capped, Result.toState_getReg]
  change (headed s).getReg .x8 = _
  rw [headed, Result.toState_getReg]
  rfl

theorem resumed_x9 (s : MachineState) :
    (resumed s).getReg .x9 = s.getMem (s.getReg .x2 + 24) := by
  rw [resumed, Result.toState_getReg]
  change (capped s).getReg .x9 = _
  rw [capped, Result.toState_getReg]
  change (headed s).getReg .x9 = _
  rw [headed, Result.toState_getReg]
  rfl

theorem resumed_x2 (s : MachineState) : (resumed s).getReg .x2 = s.getReg .x2 := by
  rw [resumed, Result.toState_getReg]
  change (capped s).getReg .x2 = _
  exact capped_x2 s

/-- Main's `ResumeData` with 15 slots. -/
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
    ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, d.tables _ (fun p hp => keep _ hp)⟩
  · rw [keep _ (by decide)]; exact paid
  · have msg (p : Word) (hp : p ∈ [48,56,64,72]) := (mem p).trans (d.message p hp)
    exact ⟨rfl, msg 48 (by decide), msg 56 (by decide), msg 64 (by decide), msg 72 (by decide), rfl⟩
  · change (restored (resumed t)).getReg .x8 = _
    rw [restored, Result.toState_getReg]
    change (resumed t).getReg .x8 = _
    rw [resumed_x8, state, show (0x18d0 : Word) + 16 = 0x18e0 from rfl, mem]
    exact d.lo
  · change (restored (resumed t)).getReg .x9 = _
    rw [restored, Result.toState_getReg]
    change (resumed t).getReg .x9 = _
    rw [resumed_x9, state, show (0x18d0 : Word) + 24 = 0x18e8 from rfl, mem]
    exact d.hi
  · rw [tested_x25, resumed_x25, state, mem, ix]
  · rw [tested_x26, resumed_x26, limitOf_resumed,
      capped_x26 state (by rw [paidT]; omega)]
  · change (restored (resumed t)).getReg .x2 = _
    rw [restored, Result.toState_getReg]
    change (resumed t).getReg .x2 = _
    rw [resumed_x2, state]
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
#print axioms capped_x26
#print axioms resume_steps
#print axioms retry_steps
#print axioms resumed_mem
#print axioms ResumeData.live

end Alias29.U2752.SignerLog.Cap
