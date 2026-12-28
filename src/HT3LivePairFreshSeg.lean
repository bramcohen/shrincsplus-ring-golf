import HT3LivePairHashSeg
import HT3Matched2752

/-! Statement and proofs; built by the lead before landing.

From a matched table, the pair hash segment of 43 steps, 190 cycles and one block ends at the scan pc in a
fresh state for some answer. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {t : MachineState} {im : Image} {base : Word} {n p : Nat}

theorem PairReady.fresh_seg (h : PairReady t) (block : CodeAt im base code) (pc : t.pc = base + 136)
    (table : HT3.Matched.Table t n p) :
    KeygenPath.Seg im t 43 190 1
      (fun v => ∃ a, v.pc = base + 308 ∧ HT3.Matched.Fresh t v a n p) :=
  (h.saved_seg block pc table.space table.fit table.modEq).mono
    (fun _ ⟨a,atScan,saved⟩ => ⟨a,atScan,HT3.Matched.fresh table saved⟩)

#print axioms PairReady.fresh_seg
end Alias29.U2752.TopHash
