import SignLogCapChildSharedAdvance2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {s t u v : MachineState} {i j k d n b : Nat} {h g : Hash}

structure Walk (h : Hash) (s t : MachineState) (b n j : Nat) : Prop where
  run : SharedRun h s t n (10+37*n)
  done : t.pc = pc 203
  hold : Hold s t
  rad : t.getReg .x3 = 131
  keep : Preserved s t
  sibling : ∀ k, k ≤ n → w (b+256*k) = s.getReg .x29 → Stored t (j+1)
  guard : ∀ k, k ≤ n → w (b+256*k) = s.getReg .x31 → Stored t 0

theorem walk (h : Hash) (hdr : Tagged s) (low : 2 ≤ j) (col : i < 2049) (deg : n ≤ 255) (hj : j ≤ 45) (ptr : s.getReg .x30 = slot j)
    (state : Current s (Base i j) n) (hp : s.pc = pc 193) (port : Port s) (room : Room (s.getReg .x30))
    (fit : Base i j + 256*n < 2^64) (x : s.getReg .x4 = w (Base i j)) (y : s.getReg .x28 = w (Base i j+256*n)) :
    ∃ t, Walk h s t (Base i j) n j := by
  induction n generalizing s with
  | zero =>
    obtain ⟨u,run,first⟩ := commonTurn h hp room
    obtain ⟨keep,saved,guard⟩ := first.records hj ptr state.wide state.narrow
    have done : u.pc = pc 203 := by
      rw [first.next,x,y,Nat.mul_zero,Nat.add_zero]
      simp [BitVec.ult]
    have rad : s.getReg .x3 = 131 := state.rad.resolve_right (fun h => by have := h.2.1; omega)
    refine ⟨u,run,done,first.toHold,first.rad.trans rad,keep,?_,?_⟩
    · intro k hk eq
      exact saved (y.trans (by simpa [show k = 0 by omega] using eq))
    · intro k hk eq
      exact guard (y.trans (by simpa [show k = 0 by omega] using eq))
  | succ n ih =>
    obtain ⟨u,run,first⟩ := commonTurn h hp room
    obtain ⟨keep,saved,guard⟩ := first.records hj ptr state.wide state.narrow
    have step : u.pc = pc 168 := by
      rw [first.next,x,y,BitVec.ult,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt fit]
      rw [if_pos (by simp only [decide_eq_true_eq]; omega)]
    obtain ⟨v,link,call,mem,serial,next⟩ := advance h hdr low hj col deg rfl state first step (first.port port) y fit
    have front := first.toHold.trans call.toHold
    have same := front.reg .x30 (by decide)
    obtain ⟨t,out⟩ := ih (hdr.move front.mem) (by omega) (same.trans ptr) next call.next (front.port port)
      (by rw [same]; exact room) (by omega) (call.base.trans (first.base.trans x)) serial
    have full := (run.trans link).trans out.run
    rw [show 0+1+n = n+1 by omega] at full
    have tail := mem.trans out.keep
    refine ⟨t,full.weaken (by omega),out.done,front.trans out.hold,out.rad,keep.trans tail,?_,?_⟩
    · intro k hk eq
      by_cases last : k = n+1
      · subst k
        exact tail _ (by omega) (saved (y.trans eq))
      exact out.sibling k (by omega) (eq.trans (front.reg .x29 (by decide)).symm)
    · intro k hk eq
      by_cases last : k = n+1
      · subst k
        exact tail _ (by decide) (guard (y.trans eq))
      exact out.guard k (by omega) (eq.trans (front.reg .x31 (by decide)).symm)

end Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
