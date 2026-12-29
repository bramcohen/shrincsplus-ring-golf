import SignLogHistory2752
import SignGatePaid
import SignReject

/-!
The scan invariant of the capped sign image (`docs/reduction/Uniform2754WorkerThreeLogCap2752.md`
§1 item 2 and §2). After `j` failed payments the scan allows absolute indices below
`bound j = 2^25 - j·2^21`, and the image stops at 15 failed payments. The index is never reset.

* `bound`, `limitOf`: the cap, read from the paid count at `0x18d8` (`x2 + 8`, `x2 = 0x18d0`).
* `Ready`: main's `Ready` (`SignGateHash`) with the limit register `x26` holding `limitOf s` in place
  of `2^25`. The field names are main's.
* `advance`: main's `advance` with the counter test against `limitOf t`.
* `exit_at`, `skip`: the counter increment and the unsigned test at `0x1368` on `im`.
* `Ready.again`, `Frame.advance_ready`: as main's, for the capped `advance`.
* `restore_steps`, `tested`: main's restore at `0x1220` for any limit `L ≤ 2^25` in `x26`.
* `Live`: main's `Live` with the slot constant 15 and an `open` field: the absolute index
  `2^25 - n` is below `bound (15 - k)`. `n` is still `2^25` minus the absolute index, so
  `Issued.Loop` keeps fuel `2^25` and one index per step.
* `Live.more`, `Live.stop`: main's `Live.more`, continuing when the next index is below the cap,
  and the reject otherwise.
* `Live.markedNext`, `Live.markedStop`: the same after the restore at `0x1220`.

Hypotheses: none. The statements carry no unused assumptions; `Live` is satisfied at the start of
the scan (`k = 15`, paid count 0, `bound 0 = 2^25`) by the same states as main's `Live` with 26
replaced by 15.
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
open Alias29.U2752.Signer.Scan (Frame Outside TargetReady Invariant exitCode restoreCode
  restore restored)
open Alias29.U2752.SignerLog.History (im)
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide

/-- The scan limit after `j` failed payments. -/
def bound (j : Nat) : Nat := 2^25 - j * 2^21

/-- The limit the capped resume loads into `x26`, from the paid count at `0x18d8`. -/
def limitOf (s : MachineState) : Nat := bound (s.getMem 0x18d8).toNat

theorem bound_le (j : Nat) : bound j ≤ 2^25 := Nat.sub_le _ _

theorem bound_anti {j j' : Nat} (le : j ≤ j') : bound j' ≤ bound j := by
  unfold bound
  have := Nat.mul_le_mul_right (2^21) le
  omega

/-- Main's `Ready` on the capped image. -/
structure Ready (entry : MachineState) (h : Hash) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1238
  header : Header entry s 3
  lo : s.getReg .x8 = (h (SaltWire.seed entry)).extractLsb' 0 64
  hi : s.getReg .x9 = ((h (SaltWire.seed entry)).extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
  ix : s.getReg .x25 = BitVec.ofNat 64 i
  limit : s.getReg .x26 = BitVec.ofNat 64 (limitOf s)

def advance (t : MachineState) (i : Nat) : MachineState :=
  (t.setReg .x25 (BitVec.ofNat 64 (i+1))).setPC (if i+1 < limitOf t then 0x1238 else 0x136c)

variable {entry s t : MachineState} {h : Hash} {i : Nat} {mark : Mark}

theorem paid_out : Outside 0x18d8 := by unfold Outside; decide

theorem Frame.limitOf (f : Frame s t) : Cap.limitOf t = Cap.limitOf s := by
  unfold Cap.limitOf
  rw [f.mem _ paid_out]

@[simp] theorem limitOf_advance (t : MachineState) (i : Nat) :
    limitOf (advance t i) = limitOf t := rfl

theorem exit_at : CodeAt im 0x1360 exitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- **`Ready.skip` on the capped image.** -/
theorem skip (ready : Ready entry h i s) (live : i < 2^25) (pc : t.pc = 0x1364) (f : Frame s t) :
    Steps im t 2 2 (advance t i) := by
  let v := execInstrBr t (.ADDI .x25 .x25 1)
  have plus : fetch im t = some (.base (.ADDI .x25 .x25 1)) :=
    (CodeAt.fetch_at exit_at 1 _ rfl t pc).trans rfl
  have vp : v.pc = 0x1368 := congrArg (· + 4) pc
  have op : fetch im v = some (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) :=
    (CodeAt.fetch_at exit_at 2 _ rfl v vp).trans rfl
  have hl : limitOf t ≤ 2^25 := by rw [Frame.limitOf f]; exact bound_le _
  have val : t.getReg .x25 + 1 = BitVec.ofNat 64 (i+1) := by
    rw [f.regs _ (by decide), ready.ix, BitVec.ofNat_add]
    rfl
  have inc : v.getReg .x25 = BitVec.ofNat 64 (i+1) := val
  have bnd : v.getReg .x26 = BitVec.ofNat 64 (limitOf t) := by
    rw [Frame.limitOf f]
    exact (f.regs _ (by decide)).trans ready.limit
  have step : ordinaryStep v (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) =
      some (advance t i) := by
    have cmp : (v.getReg .x25).ult (v.getReg .x26) = decide (i+1 < limitOf t) := by
      rw [BitVec.ult, inc, bnd, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : limitOf t < 2^64), Nat.mod_eq_of_lt (by omega : i+1 < 2^64)]
    by_cases go : i+1 < limitOf t
    · have lt : (v.getReg .x25).ult (v.getReg .x26) = true := by rw [cmp]; exact decide_eq_true go
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, lt, vp,
        advance, if_pos go, ← val]
      rfl
    · have lt : (v.getReg .x25).ult (v.getReg .x26) = false := by rw [cmp]; exact decide_eq_false go
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, lt, vp,
        advance, if_neg go, ← val]
      rfl
  exact .step plus rfl (.step op step (.refl _))

theorem Ready.again (ready : Ready entry h i s) (more : i+1 < limitOf t)
    (f : Frame s t) : Ready entry h (i+1) (advance t i) :=
  let hd := f.header ready.header
  ⟨if_pos more, ⟨hd.first,hd.m0,hd.m1,hd.m2,hd.m3,hd.pad⟩, (f.regs _ (by decide)).trans ready.lo,
    (f.regs _ (by decide)).trans ready.hi, rfl, by
      change t.getReg .x26 = BitVec.ofNat 64 (limitOf t)
      rw [Frame.limitOf f]
      exact (f.regs _ (by decide)).trans ready.limit⟩

theorem Frame.advance_ready (f : Frame s t) (target : TargetReady s mark) (i : Nat) :
    TargetReady (advance t i) mark := by
  apply (f.ready target).frame
  · intro r hr
    cases r <;> first | rfl | exact absurd hr (by decide)
  · intro p hp
    rfl

theorem restore_at : CodeAt im 0x1220 restoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- Main's `tested` against a limit `L`. -/
def tested (s : MachineState) (j L : Nat) :=
  (restored s).setPC (if j < L then 0x1238 else 0x136c)

/-- **Main's restore at `0x1220` on the capped image**, for any limit `L ≤ 2^25` in `x26`. -/
theorem restore_steps {j L : Nat} (pc : s.pc = 0x1220) (bound : j ≤ 2^25) (hL : L ≤ 2^25)
    (ix : s.getReg .x25 = BitVec.ofNat 64 j) (limit : s.getReg .x26 = BitVec.ofNat 64 L) :
    Steps im s 7 7 (tested s j L) := by
  have run : Steps im s 6 6 (restored s) := symRun_sound restore restore_at s pc True.intro
  let v := restored s
  have vp : v.pc = 0x1368 := rfl
  have op : fetch im v = some (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) :=
    (CodeAt.fetch_at exit_at 2 _ rfl v vp).trans rfl
  have lt : (v.getReg .x25).ult (v.getReg .x26) = true ↔ j < L := by
    change (s.getReg .x25).ult (s.getReg .x26) = true ↔ _
    rw [BitVec.ult, decide_eq_true_eq, ix, limit, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega : L < 2^64)]
  have step : ordinaryStep v (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) =
      some (tested s j L) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, lt, vp, tested]
    split <;> rfl
  exact run.trans (.step op step (.refl _))

/-- Main's `Live` on the capped image. -/
structure Live (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (n k : Nat) (st : St) (s : MachineState) : Prop where
  fuel : 0 < n ∧ n ≤ 2^25
  slot : 0 < k
  paid : (s.getMem 0x18d8).toNat + k = 15
  length : st.1.length + k = 15
  «open» : 2^25 - n < bound (15 - k)
  tape : ∀ j : Fin (2^25), j.val < 2^25 - n → st.2 j = h (SaltWire.index entry h j.val)
  ready : Ready entry h (2^25 - n) s
  target : TargetReady s mark
  tables : inv st.1 (fun p => s.getMem p.val)

variable {inv : Invariant} {n k : Nat} {st : St}

theorem Live.limit (l : Live entry h mark inv n k st s) : limitOf s = bound (15 - k) := by
  unfold limitOf
  rw [show (s.getMem 0x18d8).toNat = 15 - k by have := l.paid; omega]

/-- **`Live.more` on the capped image.** The next index `2^25 - n` is below the cap. -/
theorem Live.more (l : Live entry h mark inv (n+1) (k+1) st s)
    (hn : 2^25 - n < bound (15 - (k+1))) (f : Frame s t) :
    let i := 2^25 - (n+1)
    let a := h (SaltWire.index entry h i)
    Live entry h mark inv n (k+1)
      (st.1, Function.update st.2 (Refresh.pos (2^25) n) a) (advance t i) := by
  intro i a
  have upper := l.fuel.2
  have cap := bound_le (15 - (k+1))
  have eq : 2^25 - n = i+1 := by unfold i; omega
  have lim : limitOf t = bound (15 - (k+1)) := (Frame.limitOf f).trans l.limit
  refine ⟨⟨by omega, by omega⟩,l.slot,?_,l.length,hn,?_,?_,Frame.advance_ready f l.target _,?_⟩
  · change (t.getMem 0x18d8).toNat + (k+1) = 15
    rw [f.mem _ paid_out]
    exact l.paid
  · intro j hj
    change Function.update st.2 (Refresh.pos (2^25) n) a j = _
    by_cases same : j = Refresh.pos (2^25) n
    · rw [same, Function.update_self]
      rfl
    · rw [Function.update_of_ne same]
      have ne : j.val ≠ i := fun e => same (Fin.ext e)
      exact l.tape j (by omega)
  · rw [eq]
    exact l.ready.again (by rw [lim]; omega) f
  · have same : (fun p : {p : Word // Outside p} => (advance t i).getMem p.val) =
        (fun p => s.getMem p.val) := funext fun p => f.mem _ p.property
    rw [same]
    exact l.tables

/-- At the cap the capped `advance` is at the shared reject. -/
theorem Live.stop (l : Live entry h mark inv (n+1) (k+1) st s)
    (hn : ¬ 2^25 - n < bound (15 - (k+1))) (f : Frame s t) :
    (advance t (2^25 - (n+1))).pc = 0x136c := by
  have upper := l.fuel.2
  have lim : limitOf t = bound (15 - (k+1)) := (Frame.limitOf f).trans l.limit
  exact if_neg (by rw [lim]; omega)

/-- **`Live.markedNext` on the capped image**: after a history rejection the restore at
`0x1220` resumes the scan at the next index, below the cap. -/
theorem Live.markedNext (l : Live entry h mark inv (n+1) (k+1) st s)
    (more : 2^25 - n < bound (15 - (k+1))) (ix : t.getReg .x25 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ r ∈ [.x2,.x3,.x4,.x8,.x9,.x26,.x27,.x31], t.getReg r = s.getReg r)
    (mem : ∀ p, Outside p → t.getMem p = s.getMem p) :
    Live entry h mark inv n (k+1)
      (st.1, Function.update st.2 (Refresh.pos (2^25) n)
        (h (SaltWire.index entry h (2^25 - (n+1))))) (tested t (2^25 - n) (limitOf s)) := by
  have hn := l.fuel.2
  have cap := bound_le (15 - (k+1))
  have lim : limitOf s = bound (15 - (k+1)) := l.limit
  let w := tested t (2^25 - n) (limitOf s)
  -- The restored registers with the old index: a frame of `s`.
  let u := w.setReg .x25 (s.getReg .x25)
  have f : Frame s u := by
    refine ⟨?_, mem⟩
    intro r hr
    cases r <;> first | rfl | exact l.target.stride.symm | exact l.target.offset.symm |
      exact l.target.first.symm | exact absurd hr (by decide) |
      (refine Eq.trans ?_ (keep _ ?_); rfl; decide)
  have wpaid : w.getMem 0x18d8 = s.getMem 0x18d8 := mem _ paid_out
  have wlim : limitOf w = limitOf s := congrArg (fun x : Word => bound x.toNat) wpaid
  have hd := f.header l.ready.header
  refine ⟨⟨by omega, by omega⟩, l.slot, ?_, l.length, more, ?_,
    ⟨if_pos (by rw [lim]; exact more), ⟨hd.first, hd.m0, hd.m1, hd.m2, hd.m3, hd.pad⟩,
      (f.regs _ (by decide)).trans l.ready.lo, (f.regs _ (by decide)).trans l.ready.hi, ix, ?_⟩,
    (f.ready l.target).frame ?_ (fun _ _ => rfl), ?_⟩
  · exact (congrArg (fun x : Word => x.toNat + (k+1)) wpaid).trans l.paid
  · intro j hj
    change Function.update st.2 (Refresh.pos (2^25) n) (h (SaltWire.index entry h (2^25 - (n+1)))) j
      = _
    by_cases same : j = Refresh.pos (2^25) n
    · rw [same, Function.update_self]
      rfl
    · rw [Function.update_of_ne same]
      have ne : j.val ≠ 2^25 - (n+1) := fun e => same (Fin.ext e)
      exact l.tape j (by omega)
  · exact ((keep _ (by decide)).trans l.ready.limit).trans (congrArg (BitVec.ofNat 64) wlim.symm)
  · intro r hr
    cases r <;> first | rfl | exact absurd hr (by decide)
  · have same : (fun p : {p : Word // Outside p} => w.getMem p.val) =
        (fun p => s.getMem p.val) := funext fun p => mem _ p.property
    rw [same]
    exact l.tables

/-- At the cap the restore after a history rejection reaches the shared reject. -/
theorem Live.markedStop (l : Live entry h mark inv (n+1) (k+1) st s)
    (more : ¬ 2^25 - n < bound (15 - (k+1))) (t : MachineState) :
    (tested t (2^25 - n) (limitOf s)).pc = 0x136c :=
  if_neg (by rw [l.limit]; exact more)

#print axioms bound_anti
#print axioms skip
#print axioms Ready.again
#print axioms Frame.advance_ready
#print axioms restore_steps
#print axioms Live.limit
#print axioms Live.more
#print axioms Live.stop
#print axioms Live.markedNext

end Alias29.U2752.SignerLog.Cap
