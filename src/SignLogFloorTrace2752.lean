import SignLogFloorSpan2752
import SignLogHeadTrace2752

/-! Credit the actual trace of a stopped prefix. See SignLogCapFloor2752.md. -/
namespace Alias29.U2752.SignFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open KeygenPath (selfRunUntil)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix observe)
open Uniform2752.Asked (calls calls_bind calls_pure)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure CountedPath (h : Hash) (s t : MachineState) (a : Nat) : Prop where
  span : Span h s t a
  path : Issued.Path h SignerLog.image False (fun x => x = t) s

variable {h : Hash} {s t u : MachineState} {a b n c : Nat} {cut : MachineState → Prop}

theorem CountedPath.refl (h : Hash) (s : MachineState) : CountedPath h s s 0 :=
  ⟨Span.refl h s,.next rfl⟩

theorem CountedPath.trans (x : CountedPath h s t a) (y : CountedPath h t u b) :
    CountedPath h s u (a+b) := by
  refine ⟨x.span.trans y.span,x.path.bind ?_⟩
  rintro _ rfl
  exact y.path

theorem CountedPath.steps (h : Hash) (run : Steps SignerLog.image s n c t) :
    CountedPath h s t 0 := ⟨Span.steps h run,.steps run (.next rfl)⟩

theorem CountedPath.hash (h : Hash) {q : Query} (op : Issued.QueryAt SignerLog.image q s) :
    CountedPath h s (writeHash s (h q)) 1 :=
  ⟨Span.hash h op,.hash op (.next rfl)⟩

theorem map_calls {α β : Type} (h : Hash) (p : OracleComp HashSpec α) (f : α → β) :
    calls h (f <$> p) = calls h p := by
  simp only [map_eq_bind_pure_comp,calls_bind,Function.comp_apply,calls_pure,List.append_nil]

theorem stopped (h : Hash) (cut : MachineState → Prop) (k : Nat) (s : MachineState) :
    CountedPath h s (evalWithAnswerFn h (selfRunUntil SignerLog.image cut k s)).1
      (calls h (selfRunUntil SignerLog.image cut k s)).length := by
  induction k generalizing s with
  | zero => exact CountedPath.refl h s
  | succ k ih =>
    simp only [selfRunUntil]
    split
    · exact CountedPath.refl h s
    split
    · exact CountedPath.refl h s
    · rename_i op
      split
      · rename_i valid
        simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
        simp only [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_map,
          calls_bind,map_calls,List.length_append]
        exact (CountedPath.hash (s := s) h (q := hashInput s) ⟨op,valid.1,valid.2,rfl⟩).trans (ih _)
      · exact CountedPath.refl h s
    · rename_i i _ op
      split
      · exact CountedPath.refl h s
      · rename_i u step
        simp only [evalWithAnswerFn_map,map_calls]
        have run : Steps SignerLog.image s 1 (instructionCycles i + 0) u := .step op step (.refl u)
        simpa only [Nat.zero_add] using (CountedPath.steps h run).trans (ih u)

theorem counted {qs : List Query} (p : Prefix SignerLog.image h cut s t n)
    (tr : TracePrefix h cut s t n qs) : CountedPath h s t qs.length := by
  have endAt := congrArg Prod.fst (p 0)
  have list := tr 0
  rw [Nat.zero_add] at endAt list
  change (evalWithAnswerFn h (selfRunUntil SignerLog.image cut n s)).1 = t at endAt
  change calls h (selfRunUntil SignerLog.image cut n s) = qs ++ [] at list
  rw [List.append_nil] at list
  have run := stopped h cut n s
  rw [endAt,list] at run
  exact run

#print axioms CountedPath.refl
#print axioms CountedPath.trans
#print axioms CountedPath.steps
#print axioms CountedPath.hash
#print axioms map_calls
#print axioms stopped
#print axioms counted
end Alias29.U2752.SignFloor
