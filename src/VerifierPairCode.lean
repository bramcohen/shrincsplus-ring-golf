import VerifierLayerCode
import PairWriteTier

/-! Locate the pair constructor and its parity branch in the verifier.
The extra two instructions test x3 after the first six slots. -/
namespace Alias29.U2752.Verifier.Pairs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open PairWrite
open LayerDraw (part partAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

abbrev parity.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .and (.reg .x3) (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := e0 }, [], []⟩, (.ite .eq e0 (.c 0#64) (.c 0x25b4#64) (.c 0x2580#64)), .branch, 2, 2⟩
theorem parity : (symRun {} (part 354 2) 9592 2) = some parity.res := by rfl
abbrev raiseLimit.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.bin .add (.reg .x3) (.c 4#64)) }, [], []⟩, (.c 0x25b8#64), .fuel, 1, 1⟩
theorem raiseLimit : (symRun {} (part 369 1) 9652 1) = some raiseLimit.res := by rfl

def extra (l : Fin 4) := if oddRow l then 1 else 0
def cost (l : Fin 4) := cycles l 0 + 2

theorem sixAt (odd : Bool) : CodeAt image 9232 (blocks odd 0 6) := by
  cases odd <;> exact partAt 264 90 (by decide)

theorem paddedAt (l : Fin 4) :
    CodeAt image (if oddRow l then 9600 else 9652) (blocks (oddRow l) 6 (extra l)) := by
  unfold extra
  cases oddRow l
  · exact partAt 369 0 (by decide)
  · exact partAt 356 13 (by decide)

theorem layout (l : Fin 4) :
    6 + extra l = slots l 0 ∧
    97 + (blocks (oddRow l) 6 (extra l)).length = cost l ∧
    bump (if oddRow l then 9600 else 9652) (blocks (oddRow l) 6 (extra l)).length = 9652 := by
  revert l
  decide +kernel

theorem branch {s : MachineState} {l : Fin 4} (pc : s.pc = 9592)
    (count : s.getReg .x3 = BitVec.ofNat 64 (layer l.val).plain) :
    Steps image s 2 2 (parity.res.toState s) ∧
    (parity.res.toState s).pc = (if oddRow l then 9600 else 9652) ∧
    RegsPreserved [.x5] s (parity.res.toState s) := by
  refine ⟨symRun_sound parity (partAt 354 2 (by decide)) s pc trivial,?_,
    SymState.regsPreserved (st := parity.res.st) (by decide) s _⟩
  change (if (s.getReg .x3 &&& 1#64) == 0#64 then (9652 : Word) else 9600) = _
  rw [count]
  rcases shape l with ⟨p,_,odd⟩|⟨p,_,odd⟩ <;> rw [p,odd] <;> rfl

#print axioms sixAt
#print axioms paddedAt
#print axioms layout
#print axioms branch
end Alias29.U2752.Verifier.Pairs
