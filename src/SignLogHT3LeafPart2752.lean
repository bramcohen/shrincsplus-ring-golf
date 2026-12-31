import HT3LaunchOrderedPrefix2752
import LeafRetained
import HonestCompressionBlocks
import Top2752Leaves

/-! See SignLogHT3LeafSeek2752 and SignLogHT3LeafCost2752. -/
namespace Alias29.U2752.SignerLog.LeafSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Asked (calls)
open HT3.Launch.Group (CallTrace)
open Retained (Trace)
set_option autoImplicit false
set_option maxRecDepth 6000

def actual (h : Hash) (s : MachineState) (k : ℕ) :=
  calls h (Riscv.execute (LeafMark.Mode.image .sign) k s)

structure Part (h : Hash) (s t : MachineState) (k : ℕ) (xs : List Query) : Prop where
  run : Trace h s t k
  sub : xs.Sublist (actual h s k)

variable {s t u : MachineState} {h : Hash} {j k c b : ℕ} {xs ys : List Query}

theorem Part.empty (a : Trace h s t k) : Part h s t k [] := ⟨a,List.nil_sublist _⟩

theorem Part.trans (a : Part h s t j xs) (d : Part h t u k ys) :
    Part h s u (j+k) (xs++ys) := by
  refine ⟨a.run.trans d.run,?_⟩
  obtain ⟨_,_,p⟩ := a.run
  unfold actual
  rw [Nat.add_comm j k,(CallTrace.of_run p).path]
  exact a.sub.append d.sub

theorem Part.before (a : Trace h s t j) (d : Part h t u k ys) :
    Part h s u (j+k) ys := (Part.empty a).trans d

theorem Part.after (a : Part h s t j xs) (d : Trace h t u k) :
    Part h s u (j+k) xs := by
  simpa only [List.append_nil] using a.trans (Part.empty d)

theorem count {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    (calls h p).length = Alias29.Contest.calls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change (q :: calls h (k (h q))).length = 1 + Alias29.Contest.calls h (k (h q))
    rw [List.length_cons, ih (h q), Nat.add_comm]

theorem actual_le (r : LeafMark.Runs .sign h s t k c b) : (actual h s k).length ≤ b := by
  have ex := r 0
  rw [Nat.zero_add] at ex
  have eq : (evalWithAnswerFn h (Riscv.execute (LeafMark.Mode.image .sign) k s)).compressions =
      b + 0 := congrArg Execution.compressions ex
  rw [Riscv.execute_compressions,Alias29.Contest.compBlocks_eq_calls_add,Nat.add_zero] at eq
  unfold actual
  rw [count,← eq]
  exact Nat.le_add_right _ _

theorem exact_leaves {sk : SecretKey} (r : LeafMark.Runs .sign h s t k c 380723)
    (a : Part h s t k (calls h (Top.leaves sk))) :
    actual h s k = calls h (Top.leaves sk) := by
  apply Eq.symm
  apply a.sub.eq_of_length
  exact Nat.le_antisymm a.sub.length_le (by rw [count,Top.leaves_calls]; exact actual_le r)

#print axioms Part.trans
#print axioms actual_le
#print axioms exact_leaves
end Alias29.U2752.SignerLog.LeafSeek
