import SignLogA5ReachBucket2752
import SignLogA5TipReturn2752
import StepsVerificationPaths

/-! Keep permission and cycle accounting on one menu trace. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

structure Meter (q : Hash) (p : Place) (s t : MachineState) (n b d : ℕ) : Prop where
  trace : good q ownerStop (.leaf p) s t n
  charge : Charge q s t b (n+d)

variable {s t u : MachineState} {n b c m d e : ℕ} {q : Hash} {p : Place}

theorem Meter.trans (a : Meter q p s t n b d) (z : Meter q p t u m c e) :
    Meter q p s u (n+m) (b+c) (d+e) :=
  ⟨goodTrans _ _ _ _ _ _ _ _ a.trace z.trace,(a.charge.trans z.charge).weaken (by omega)⟩

theorem Meter.raise (a : Meter q p s t n b d) (hb : b ≤ c) (hd : d ≤ e) :
    Meter q p s t n c e := by
  obtain ⟨i,pre,le⟩ := a.charge.prefixRun
  exact ⟨a.trace,fun post ok => (a.charge.segment post ok).weaken hb (by omega),i,pre,by omega⟩

theorem Meter.refl : Meter q p s s 0 0 0 :=
  ⟨goodRefl,fun _ ok => .next ok,0,Issue.Prefix.refl,le_rfl⟩

theorem Meter.steps (q : Hash) (p : Place) (run : Steps image s n c t)
    (out : ¬ Direct.inside Issue.OwnerExit.windows t.pc) : Meter q p s t n 0 (c-n) := by
  have trace := Sides.quiet q p run out
  have le := run.le_cycles
  have bill : Charge q s t 0 c := ⟨fun _ ok => .steps run (.next ok),n,trace.1,by omega⟩
  exact ⟨trace,bill.weaken (by omega)⟩

theorem Meter.same (a : Meter q p s t n b d) (z : Meter q p s u n c e) : t = u := by
  exact congrArg Prod.fst ((a.trace.1 0).symm.trans (z.trace.1 0))

#print axioms Meter.trans
#print axioms Meter.raise
#print axioms Meter.refl
#print axioms Meter.steps
#print axioms Meter.same
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
