import SignHT3LegacyCode2752
import HT3FirstEntry2752
import TopTwinsCode
import TopSeekDispatch
import LeafTreeCall
import Alias29ColumnContest
import Alias29Sim
import ShrincsGolf.Programs
import RunPreservesCost
import Uniform2752FloorBridge
import Images2752
import Admission2752
import VerificationFixedHash
import SignLoopTermination
import Keygen2752
import HonestCostTransfer
import SignAverageMoment
import IssuedSignatures
set_option autoImplicit false
namespace Alias29.U2752.KeygenFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (hashCalls hashCalls_bind hashCalls_map ExecSim)
open LeafMark (Mode Runs)
abbrev start (sk : SecretKey) : MachineState := initialState images2752 .keygen sk
def PrefixCalls (m : Mode) (h : Hash) (s t : MachineState) (k n : ℕ) : Prop :=
 ∀ fuel, Alias29.Contest.calls h (Riscv.execute m.image (fuel + k) s) =
   Alias29.Contest.calls h (Riscv.execute m.image fuel t) + n
theorem PrefixCalls.trans {m : Mode} {h : Hash} {s t u : MachineState} {a b i j : ℕ}
  (x : PrefixCalls m h s t a b) (y : PrefixCalls m h t u i j) :
  PrefixCalls m h s u (a + i) (b + j) := by
 intro fuel
 rw [Nat.add_comm a i, ← Nat.add_assoc, x, y]
 omega
theorem PrefixCalls.ordinary {m : Mode} {h : Hash} {s t : MachineState} {a c : ℕ}
  (trace : Steps m.image s a c t) : PrefixCalls m h s t a 0 := by
 intro fuel
 rw [trace.execute, Alias29.Contest.calls_map, Nat.add_zero]
theorem PrefixCalls.call {m : Mode} {h : Hash} {s : MachineState}
  (op : fetch m.image s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
  (valid : hashArgumentsValid s = true) :
  PrefixCalls m h s (writeHash s (h (hashInput s))) 1 1 := by
 intro fuel
 rw [execute_hash fuel op mode valid, Alias29.Contest.calls_bind, Alias29.Contest.calls_query,
  Alias29.Contest.calls_map]
 have : evalWithAnswerFn h (HashSpec.query (hashInput s)) = h (hashInput s) := rfl
 rw [this]
 omega
theorem hkg_of_prefix
  (pre : ∀ h sk, ∃ w i, i ≤ CYCLE_LIMIT ∧ PrefixCalls .keygen h (start sk) w i 380724) :
  ∀ h sk, 380724 ≤ Alias29.Contest.calls h
    (Alias29.Contest.machinePrograms images2752 .keygen sk) := by
 intro h sk
 obtain ⟨w, i, hi, p⟩ := pre h sk
 refine le_of_le_of_eq ?_ ((Uniform2752.FloorBridge.machine_calls images2752 h sk).trans
  (Uniform2752.FloorBridge.run_calls images2752 .keygen sk h)).symm
 have hc : CYCLE_LIMIT = (CYCLE_LIMIT - i) + i := by omega
 have e := p (CYCLE_LIMIT - i)
 rw [← hc] at e
 change 380724 ≤ Alias29.Contest.calls h (Riscv.execute (Mode.image .keygen) CYCLE_LIMIT (start sk))
 rw [e]
 omega
#print axioms PrefixCalls.trans
#print axioms PrefixCalls.ordinary
#print axioms PrefixCalls.call
#print axioms hkg_of_prefix
end Alias29.U2752.KeygenFloor
