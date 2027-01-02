import SignLogCapLowerUntil2752
import SignLogUntilPrefix2752
import SignLogLinear2752

/-! See docs/reduction/FreshMeterGuard2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.Scan.PathWindow (Quiet)
open Signer.Scan.Attached (Layer)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

structure Guarded (h : Hash) (guard : MachineState → Prop)
    (s t : MachineState) (b o : Nat) : Prop where
  fixed : FixedSegment SignerLog.image h (Eq t) s b o
  prefix : ∃ n, Prefix SignerLog.image h guard s t n

variable {h : Hash} {guard : MachineState → Prop}
variable {s t u : MachineState} {b o c d : Nat}

theorem Guarded.trans (first : Guarded h guard s t b o)
    (next : Guarded h guard t u c d) : Guarded h guard s u (b+c) (o+d) := by
  obtain ⟨n,front⟩ := first.prefix
  obtain ⟨m,back⟩ := next.prefix
  refine ⟨first.fixed.bind ?_,⟨n+m,front.trans back⟩⟩
  intro w eq
  subst w
  exact next.fixed

theorem Guarded.next : Guarded h guard s s 0 0 :=
  ⟨.next rfl,⟨0,Prefix.refl⟩⟩

theorem Guarded.steps {k price : Nat} (run : Steps SignerLog.image s k price t)
    (quiet : Quiet SignerLog.image guard s t k) : Guarded h guard s t 0 price :=
  ⟨.steps run (.next rfl),⟨k,(quiet.sound h).1⟩⟩

theorem Guarded.hash (outside : ¬ guard s)
    (op : fetch SignerLog.image s = some (.base .ECALL))
    (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true) :
    Guarded h guard s (writeHash s (h (hashInput s))) (hashInput s).blocks 0 :=
  ⟨.hash op mode valid (.next rfl),⟨1,Prefix.hash outside op mode valid⟩⟩

theorem Guarded.weaken (run : Guarded h guard s t b o) (hb : b ≤ c) (ho : o ≤ d) :
    Guarded h guard s t c d :=
  ⟨run.fixed.weaken hb ho,run.prefix⟩

theorem UntilWith.guarded_pre {p : Place} {l : Layer} {I : Invariant}
    {B O : Nat} (tail : UntilWith h p l I (Guarded h guard) t b o)
    (run : Guarded h guard s t c d) (pass : Pass s t)
    (blocks : c+b ≤ B) (cycles : d+o ≤ O) :
    UntilWith h p l I (Guarded h guard) s B O := by
  apply UntilWith.pre tail run _ pass blocks cycles
  intro u x y path
  exact run.trans path

theorem UntilWith.guarded_forget {p : Place} {l : Layer} {I : Invariant}
    (run : UntilWith h p l I (Guarded h guard) s b o) : Until h p l I s b o := by
  obtain ⟨u,c,d,left,rest,path,hb,ho,pass,stop,next⟩ := run
  exact ⟨u,c,d,left,rest,path.fixed,hb,ho,pass,stop,next⟩

#print axioms Guarded.next
#print axioms Guarded.steps
#print axioms Guarded.hash
#print axioms Guarded.trans
#print axioms Guarded.weaken
#print axioms UntilWith.guarded_pre
#print axioms UntilWith.guarded_forget
end Alias29.U2752.LogHeap.Meter
