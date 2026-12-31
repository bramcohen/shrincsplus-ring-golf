import SignHT3LegacyCode2752
import HT3FirstEntry2752
import TopTwinsCode
import TopSeekDispatch
import LeafTreeCall
import SignRevealTopCode
import SignEntry2752
import TopHashEntry
import TopBatchNextReuse
import WordMem
import HT3BeforeLists2752
import HT3LaunchCallTrace
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Asked (calls calls_bind calls_pure)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
variable {m : Mode} {h : Hash} {s x z t w : MachineState}
 {seed : BitVec 128} {ra sp : Word} {p c b i k : Nat}
private theorem calls_split (im : Image) (h : Hash) : ∀ n s,
  let r := evalWithAnswerFn h (Riscv.execute im n s)
  r.exit = .unfinished → ∀ fuel,
   calls h (Riscv.execute im (fuel+n) s) =
    calls h (Riscv.execute im n s) ++ calls h (Riscv.execute im fuel r.state) := by
 intro n
 induction n with
 | zero => intro s _ _ fuel; rfl
 | succ n ih =>
   intro s
   dsimp only
   intro e fuel
   rw [Nat.add_succ]
   revert e
   rw [Riscv.execute.eq_2 im s n, Riscv.execute.eq_2 im s (fuel+n)]
   split
   · intro e; contradiction
   · split
     · rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
       intro e
       simp only [calls_bind, calls_pure, List.append_nil]
       let next := writeHash s (h (hashInput s))
       change (hashInput s) :: calls h (Riscv.execute im (fuel+n) next) = _
       exact congrArg (List.cons (hashInput s)) (ih next e fuel)
     · split
       · intro e
         change (if _ then Exit.success else Exit.failure) = .unfinished at e
         split at e <;> contradiction
       · intro e; contradiction
   · split
     · intro e; contradiction
     · rename_i next _
       rw [evalWithAnswerFn_bind]
       intro e
       simp only [calls_bind, calls_pure, List.append_nil]
       exact ih next e fuel
theorem CallTrace.of_run (run : Runs m h s z p c b) :
  CallTrace m h s z p (calls h (Riscv.execute m.image p s)) := by
 have ex := run 0
 rw [Nat.zero_add] at ex
 have e : (evalWithAnswerFn h (Riscv.execute m.image p s)).exit = .unfinished :=
  congrArg Execution.exit ex
 have dest : (evalWithAnswerFn h (Riscv.execute m.image p s)).state = z :=
  congrArg Execution.state ex
 constructor
 intro fuel
 rw [calls_split m.image h p s e fuel, dest]
#print axioms CallTrace.of_run
end Alias29.U2752.HT3.Launch.Group
