import SignLogCapFirstReturn2752

/-! Adapt the shared fixed-price return lemma to the keyed witness proof. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem LivePath.retarget_fixedSegment {im : Image} {h : Hash}
    {P Q : MachineState → Prop} {s t : MachineState} {n b o : Nat}
    (live : LivePath im h s t n) (done : Q t)
    (run : FixedSegment im h P s b o) (ends : ∀ v, P v → v.pc = 0x1010) :
    FixedSegment im h Q s b o :=
  live.until_return run ends done

#print axioms LivePath.retarget_fixedSegment
end Alias29.U2752.SignerLog.HT3Return
