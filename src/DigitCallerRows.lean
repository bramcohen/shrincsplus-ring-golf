import DigitCallerCode
import DigitScanHalf

/-! §3.4. The descriptor stream selects a suffix row for every
position. The output window must be disjoint from the descriptors
and the referenced rows. Different positions may use the same row. -/

namespace Alias29.U2752.DigitCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Rank Uniform2752.Rank.WordScan
open Uniform2753.CountScreen (Digits)
set_option autoImplicit false

def Frame (s t : MachineState) (out k : Nat) : Prop :=
  ∀ w, w.toNat < out ∨ out + 8*k ≤ w.toNat → t.getMem w = s.getMem w

structure Region (out k a size : Nat) : Prop where
  aligned : a % 8 = 0
  fits : a + size ≤ MEMORY_BYTES
  apart : a + size ≤ out ∨ out + 8*k ≤ a

/-- The head descriptor holds the address of the table for the
*tail* and the width of the current digit. The protected window
can cover more digits than this half, e.g. both halves together. -/
inductive Rows (s : MachineState) (out k : Nat) : {n : Nat} → Nat → Digits n → Prop
  | nil {desc : Nat} {w : Digits 0} : Rows s out k desc w
  | cons {desc a n : Nat} {w : Digits (n+1)}
      (pair : Region out k desc 16) (row : Region out k a (8*436))
      (ptr : s.getMem (BitVec.ofNat 64 desc) = BitVec.ofNat 64 a)
      (width : (s.getMem (BitVec.ofNat 64 (desc+8))).toNat = w 0)
      (word : ∀ i (hi : i < 436), s.getMem (BitVec.ofNat 64 (a+8*i)) =
        (build (Fin.tail w)).table[i])
      (tail : Rows s out k (desc+16) (Fin.tail w)) :
      Rows s out k desc w

variable {s t : MachineState} {out k a size desc n : Nat} {w : Digits n}

theorem Region.read (region : Region out k a size) (frame : Frame s t out k)
    {p : Nat} (le : a ≤ p) (lt : p < a+size) :
    t.getMem (BitVec.ofNat 64 p) = s.getMem (BitVec.ofNat 64 p) := by
  apply frame
  obtain ⟨_, fits, apart⟩ := region
  unfold MEMORY_BYTES at fits
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem Rows.keep {out' k' : Nat} (rows : Rows s out k desc w) (frame : Frame s t out k)
    (lo : out ≤ out') (hi : out'+8*k' ≤ out+8*k) : Rows t out' k' desc w := by
  have sub {p m : Nat} (h : Region out k p m) : Region out' k' p m :=
    ⟨h.aligned, h.fits, by have := h.apart; omega⟩
  induction rows with
  | nil => exact .nil
  | cons pair row ptr width word _ ih =>
    refine .cons (sub pair) (sub row) ?_ ?_ ?_ ih
    · rw [pair.read frame le_rfl (by omega), ptr]
    · rw [pair.read frame (by omega) (by omega), width]
    · intro i hi
      rw [row.read frame (by omega) (by omega), word i hi]

/-- The per-position charge includes both descriptor loads,
the complete scan, the store and the four loop-control instructions. -/
def price (d : W) := 15 + 7*d.toNat

structure Turn (s t : MachineState) (pc : Word) (desc out : Nat)
    (w : Digits (n+1)) (v r : W) : Prop where
  next : t.pc = loopPC pc n
  cursors : Cursors t (desc+16) (out+8) n
  regs : RegsPreserved clobber s t
  frame : Frame s t out 1
  stored : t.getMem (BitVec.ofNat 64 out) = (build w).run v r 0
  total : (t.getReg .x13).toNat + ((build w).run v r 0).toNat = v.toNat
  small : (t.getReg .x13).toNat < 436
  valid : (t.getReg .x10).toNat < (words (Fin.tail w) (t.getReg .x13).toNat).card
  digits : ∀ i : Fin n, (build (Fin.tail w)).run (t.getReg .x13) (t.getReg .x10) i =
    (build w).run v r i.succ

theorem turn {im : Image} {pc : Word} {w : Digits (n+1)} {v r : W}
    (hc : CodeAt im pc code) (here : s.pc = pc + 4#64)
    (aligned : out % 8 = 0) (fits : out + 8 ≤ MEMORY_BYTES)
    (rows : Rows s out (n+1) desc w) (cur : Cursors s desc out (n+1))
    (sum : s.getReg .x13 = v) (rank : s.getReg .x10 = r)
    (h : Fits w) (small : v.toNat < 436) (valid : r.toNat < (words w v.toNat).card) :
    let c := price ((build w).run v r 0)
    ∃ t, Steps im s c c t ∧ Turn s t pc desc out w v r ∧
      Rows t (out+8) n (desc+16) (Fin.tail w) := by
  cases rows with
  | @cons _ a _ _ pair row ptr width word tail =>
    obtain ⟨x, xs, xp, xr, xm, base, limit⟩ :=
      read hc here cur.source pair.aligned pair.fits
    have scan : CodeAt im x.pc DigitScan.code := by
      rw [xp]
      exact CodeAt.sub hc 3 13 (by decide)
    obtain ⟨y, ys, yout, _⟩ := DigitScan.halfDigit (w := w) scan row.aligned row.fits
      (fun i hi => (xm _).trans (word i hi)) (base.trans ptr)
      ((xr .x13 (by decide)).trans sum) ((xr .x10 (by decide)).trans rank)
      (by rw [limit, width]) h small valid
    have yp : y.pc = pc + 64#64 := by rw [yout.pc, xp, BitVec.add_assoc]; rfl
    have yr : RegsPreserved [.x8,.x16,.x10,.x13,.x15,.x17,.x18] s y :=
      xr.trans yout.regs (by decide) (by decide)
    have yc : Cursors y desc out (n+1) :=
      ⟨(yr _ (by decide)).trans cur.source, (yr _ (by decide)).trans cur.target,
        (yr _ (by decide)).trans cur.count⟩
    obtain ⟨t, ts, tp, tr, tc, tm⟩ :=
      save hc yp yc (by have := h.length; omega) aligned fits
    have digit : y.getReg .x18 = (build w).run v r 0 := by rw [← yout.cons, Fin.cons_zero]
    have frame : Frame s t out 1 := by
      intro p outside
      have ne : p ≠ BitVec.ofNat 64 out := by
        rintro rfl
        unfold MEMORY_BYTES at fits
        rw [bv_ofNat_toNat_of_lt (by omega)] at outside
        omega
      rw [tm, if_neg ne, yout.mem, xm]
    have before : Frame s t out (n+1) := fun p hp => frame p (by omega)
    refine ⟨t, (xs.trans (ys.trans ts)).of_eq ?_ ?_,
      ⟨tp, tc, yr.trans tr (by decide) (by decide), frame, ?_, ?_, ?_, ?_, ?_⟩,
      tail.keep before (by omega) (by omega)⟩
    · unfold price DigitScan.hitCost; omega
    · unfold price DigitScan.hitCost; omega
    · rw [tm, if_pos rfl, digit]
    · rw [tr .x13 (by decide), ← digit]
      exact yout.exactSum
    · rw [tr .x13 (by decide)]
      exact yout.small
    · rw [tr .x13 (by decide), tr .x10 (by decide)]
      exact yout.valid
    · intro i
      rw [tr .x13 (by decide), tr .x10 (by decide), ← yout.cons, Fin.cons_succ]

#print axioms Rows.keep
#print axioms turn
end Alias29.U2752.DigitCaller
