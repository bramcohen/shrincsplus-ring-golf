import SignLogImage2752
import IssuedPaths
import EvaluatedExecuteSplit
import Uniform2752AskedReads
import Alias29ColumnContest

/-! Nonterminal intervals with raw call credits on the switched signer.
See docs/reduction/SignLogCapFloor2752.md. -/
namespace Alias29.U2752.SignFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Asked (calls calls_bind calls_pure)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

theorem length_calls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    (calls h p).length = Alias29.Contest.calls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change (q :: calls h (k (h q))).length = 1 + Alias29.Contest.calls h (k (h q))
    rw [List.length_cons, ih (h q), Nat.add_comm]

/-- The split from HT3LaunchImageCalls, for arbitrary image and fuel. -/
theorem ordered_split (im : Image) (h : Hash) : ∀ n s,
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

variable {h : Hash} {im : Image} {s t u : MachineState} {k a b c f : Nat}

theorem raw_split (live : (evalWithAnswerFn h (Riscv.execute im k s)).exit = .unfinished)
    (r : Nat) :
    Alias29.Contest.calls h (Riscv.execute im (k+r) s) =
      Alias29.Contest.calls h (Riscv.execute im k s) +
      Alias29.Contest.calls h (Riscv.execute im r (evalWithAnswerFn h (Riscv.execute im k s)).state) := by
  have eq := congrArg List.length (ordered_split im h k s live r)
  rw [Nat.add_comm r k, List.length_append, length_calls, length_calls, length_calls] at eq
  exact eq

def Span (h : Hash) (s t : MachineState) (a : Nat) : Prop :=
  ∃ k, (evalWithAnswerFn h (Riscv.execute SignerLog.image k s)).exit = .unfinished ∧
    (evalWithAnswerFn h (Riscv.execute SignerLog.image k s)).state = t ∧
    a ≤ Alias29.Contest.calls h (Riscv.execute SignerLog.image k s)

theorem Span.refl (h : Hash) (s : MachineState) : Span h s s 0 :=
  ⟨0,rfl,rfl,Nat.zero_le _⟩

theorem Span.weaken (x : Span h s t a) (le : b ≤ a) : Span h s t b := by
  obtain ⟨n,e,p,q⟩ := x
  exact ⟨n,e,p,le.trans q⟩

theorem Span.trans (x : Span h s t a) (y : Span h t u b) : Span h s u (a+b) := by
  obtain ⟨i,live,st,lo⟩ := x
  obtain ⟨j,more,fin,hi⟩ := y
  refine ⟨i+j,?_,?_,?_⟩
  · rw [evaluated_execute_split,resume,if_pos live,st]
    exact more
  · rw [evaluated_execute_split,resume,if_pos live,st]
    exact fin
  · rw [raw_split live,st]
    exact Nat.add_le_add lo hi

theorem Span.steps (h : Hash) (run : Steps SignerLog.image s k c t) : Span h s t 0 := by
  refine ⟨0+k,?_,?_,Nat.zero_le _⟩ <;> rw [run.execute,evalWithAnswerFn_map] <;> rfl

theorem Span.hash {q : Query} (h : Hash) (op : Issued.QueryAt SignerLog.image q s) :
    Span h s (writeHash s (h q)) 1 := by
  obtain ⟨fetch,mode,valid,rfl⟩ := op
  refine ⟨0+1,?_,?_,?_⟩
  · rw [evaluated_hash_step h 0 fetch mode valid]
    rfl
  · rw [evaluated_hash_step h 0 fetch mode valid]
    rfl
  · rw [execute_hash 0 fetch mode valid,Alias29.Contest.calls_bind,Alias29.Contest.calls_query]
    exact Nat.le_add_right _ _

theorem Span.ofPath (path : Issued.Path h SignerLog.image False (fun x => x = t) s) :
    Span h s t 0 := by
  induction path with
  | next p => subst p; exact Span.refl _ _
  | steps run _ ih => exact (Span.steps h run).trans ih
  | hash op _ ih => exact ((Span.hash h op).trans ih).weaken (Nat.zero_le _)
  | miss bad _ | fault bad _ _ _ | stop bad _ _ _ => contradiction

theorem Span.peel (x : Span h s t a)
    (ok : (evalWithAnswerFn h (Riscv.execute SignerLog.image f s)).exit = .success) :
    ∃ r, (evalWithAnswerFn h (Riscv.execute SignerLog.image r t)).exit = .success ∧
      a + Alias29.Contest.calls h (Riscv.execute SignerLog.image r t) ≤
        Alias29.Contest.calls h (Riscv.execute SignerLog.image f s) := by
  obtain ⟨n,live,st,lo⟩ := x
  have fit : n ≤ f := by
    by_contra bad
    have stable := evaluated_execute_stable SignerLog.image h f s (n-f) (by rw [ok]; decide)
    rw [show f+(n-f) = n by omega] at stable
    rw [stable,ok] at live
    contradiction
  have len : n+(f-n) = f := Nat.add_sub_of_le fit
  refine ⟨f-n,?_,?_⟩
  · rw [← len,evaluated_execute_split,resume,if_pos live,st] at ok
    exact ok
  · have cnt := raw_split live (f-n)
    rw [len,st] at cnt
    rw [cnt]
    exact Nat.add_le_add_right lo _

theorem Span.floor (x : Span h s t a)
    (ok : (evalWithAnswerFn h (Riscv.execute SignerLog.image f s)).exit = .success) :
    a ≤ Alias29.Contest.calls h (Riscv.execute SignerLog.image f s) := by
  obtain ⟨_,_,le⟩ := x.peel ok
  exact (Nat.le_add_right _ _).trans le

#print axioms length_calls
#print axioms ordered_split
#print axioms raw_split
#print axioms Span.refl
#print axioms Span.weaken
#print axioms Span.trans
#print axioms Span.steps
#print axioms Span.hash
#print axioms Span.ofPath
#print axioms Span.peel
#print axioms Span.floor
end Alias29.U2752.SignFloor
