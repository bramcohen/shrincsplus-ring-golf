import SignLogCode2752
import VerificationFixedHash

/-! Fixed end states for charged windows in LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure Leg (q : Hash) (s t : MachineState) (b c : Nat) : Prop where
  path : FixedSegment image q (Eq t) s b c

variable {s t u : MachineState} {b c d e n : Nat} {q : Hash}

theorem Leg.refl (q : Hash) (s : MachineState) : Leg q s s 0 0 :=
  ⟨.next rfl⟩

theorem Leg.steps (q : Hash) (run : Steps image s n c t) : Leg q s t 0 c :=
  ⟨.steps (o := 0) run (.next rfl)⟩

theorem Leg.request (q : Hash) (op : fetch image s = some (.base .ECALL))
    (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true)
    (one : (hashInput s).blocks = 1) :
    Leg q s (writeHash s (q (hashInput s))) 1 0 := by
  constructor
  rw [← one]
  exact .hash (b := 0) op mode valid (.next rfl)

theorem Leg.trans (x : Leg q s t b c) (y : Leg q t u d e) : Leg q s u (b+d) (c+e) := by
  refine ⟨x.path.bind (b' := d) (o' := e) ?_⟩
  rintro _ rfl
  exact y.path

theorem Leg.weaken (x : Leg q s t b c) (hb : b ≤ d) (hc : c ≤ e) : Leg q s t d e :=
  ⟨x.path.weaken hb hc⟩

#print axioms Leg.refl
#print axioms Leg.steps
#print axioms Leg.request
#print axioms Leg.trans
#print axioms Leg.weaken
end Alias29.U2752.LogCap.OwnerWalk
