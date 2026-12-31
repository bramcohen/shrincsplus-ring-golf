import HT3LaunchLazyRow2752

/-! Statement and proofs; built by the lead before landing.

The draw at frame 64 with one partner at 0x3c5790 and the drawn slot 0x3c3050 misses every earlier partner when the two labels differ. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {f : MachineState}

theorem miss64_skipped (a : Draw) (ha : a = ⟨64,1,false,0,0x3c3050,0x3c5790⟩)
    (hne : label f 0x3c3050 ≠ label f 0x3c5790) : a.missed f a.remaining := by
  subst ha
  intro r hr
  have h0 : r = 0 := by
    change r < 1 at hr
    omega
  subst h0
  intro heq
  apply hne
  have p : (⟨64,1,false,0,0x3c3050,0x3c5790⟩ : Draw).partner 0 = 0x3c5790 := by
    unfold Draw.partner Draw.cursor
    decide +kernel
  unfold Draw.equal at heq
  rw [p] at heq
  exact heq

#print axioms miss64_skipped
end Alias29.U2752.HT3.Launch.Group.Lazy
