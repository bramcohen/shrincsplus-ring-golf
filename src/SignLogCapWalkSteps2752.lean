import SignLogCapWalkTicket2752
import SignLogCapOwnerClose2752

/-! The first completed owner exit by descent on the sum of remaining
allowances. No equality of hash answers is assumed. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

abbrev Live := Budget → MachineState → Prop

inductive Edge (h : Hash) (done : MachineState → Prop) (live : Live)
    (a : Budget) (s : MachineState) : Prop where
  | finish (exit : done s)
  | step (tag : Ticket) (n : Nat) (b : Budget)
      (pay : Spend a (tag.fee n) b) (pos : 0 < (tag.fee n).fuel)
      (run : FixedSegment image h (fun t => done t ∨ live b t) s
        (tag.fee n).blocks (tag.fee n).ordinary)

variable {h : Hash} {live : Live} {done : MachineState → Prop}
    {a : Budget} {s : MachineState}

theorem follow (progress : ∀ x t, live x t → Edge h done live x t)
    (start : live a s) :
    FixedSegment image h done s a.blocks a.ordinary := by
  suffices aux : ∀ n, a.fuel ≤ n → FixedSegment image h done s a.blocks a.ordinary from
    aux _ le_rfl
  intro n
  induction n generalizing a s with
  | zero =>
    intro bound
    cases progress a s start with
    | finish exit => exact (FixedSegment.next exit).weaken (Nat.zero_le _) (Nat.zero_le _)
    | step tag k b pay pos _ => have := pay.decrease pos; omega
  | succ n ih =>
    intro bound
    cases progress a s start with
    | finish exit => exact (FixedSegment.next exit).weaken (Nat.zero_le _) (Nat.zero_le _)
    | step tag k b pay pos run =>
      have lt := pay.decrease pos
      refine (run.bind (b' := b.blocks) (o' := b.ordinary) ?_).weaken pay.blocks pay.work
      rintro t (exit|more)
      · exact (FixedSegment.next exit).weaken (Nat.zero_le _) (Nat.zero_le _)
      · exact ih more (by omega)

#print axioms follow
end Alias29.U2752.LogCap.OwnerWalk
