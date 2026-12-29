import HT3LaunchThird2752

/-! Statement and proofs; built by the lead before landing.

After the insertion keep, the zeroing step and a kept step, every third safe word is that of the starting state. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem InsertKeep.third_safe {s t u v : MachineState} (b : InsertKeep s t)
    (a : TopSeek.AfterZero (Frames.addr 128) t u) (k : TopSeek.Kept u v) :
    ∀ q, thirdSafe q → v.getMem q = s.getMem q := by
  intro q safe
  obtain ⟨lo,hi,h513,h256,hcur,h128⟩ := safe
  exact (congrFun k.mem q).trans ((a.keep q h128).trans (b.mem q lo hi h513 h256 hcur))

#print axioms InsertKeep.third_safe
end Alias29.U2752.HT3.Launch
