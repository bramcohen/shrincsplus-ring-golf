import HT3LiveFirstPairBank
import HT3LaunchPair2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, the first matched pair extends a retained range over the first 389340 leaf words by its steps. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FirstPair.retained_range {h : Hash} {initial s w : MachineState} {k n : Nat}
    (b : FirstPair .sign s w) (path : Runs .sign h s w (105+k) (252+k) 1)
    (marks : Retained.Range h initial s 0 389340 n) :
    Retained.Range h initial w 0 389340 (n+(105+k)) :=
  marks.trans (Retained.skip ⟨252+k,1,path⟩ marks.bound b.bank)

#print axioms FirstPair.retained_range
end Alias29.U2752.HT3.Launch
