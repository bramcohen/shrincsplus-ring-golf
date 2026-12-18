import Alias29SrRef5
import Alias29Refusal
namespace Alias29.Images.FieldTree.Sr.SearchP
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.Match
set_option maxRecDepth 4200
set_option maxHeartbeats 290000
noncomputable section
variable (h : Hash) (c : Ctx)

open Alias29.SearchCost (lost)
open Alias29.Shortage (Ans)
abbrev IdPair := Nat × Nat
def continues (A : Judge) (read : IdPair → Ans) (ps : List IdPair) (n j : Nat) :=
  lost A.ok A.bad read (ps.take n) (j+1) = false
theorem room {A : Judge} {read : IdPair → Ans} {ps : List IdPair} {n j : Nat}
    (e : continues A read ps n j) : 0 < n ∧ ps ≠ [] := by
  unfold continues at e
  cases n <;> cases ps <;> simp [lost] at e ⊢
theorem refusal {A : Judge} {read : IdPair → Ans} {p : IdPair} {ps : List IdPair} {n j : Nat}
    (e : continues A read (p::ps) n j) (no : A.ok (read p) ≠ true) :
    (A.stop j (read p) || n == 1) = false ∧ continues A read ps (n-1) (A.left j (read p)) := by
  cases n with
  | zero => exact absurd (room e).1 (by decide)
  | succ n =>
    unfold continues at e
    rw [List.take_succ_cons,lost,if_neg no] at e
    unfold Judge.left Judge.stop
    by_cases u : A.bad (read p) = true
    · rw [if_pos u] at e
      cases j with
      | zero => cases ps <;> cases n <;> simp [lost] at e
      | succ j =>
        have eh : continues A read ps n j := e
        exact ⟨by simp [u,(room eh).1.ne'],by rw [if_pos u];exact eh⟩
    · rw [if_neg u] at e
      have eh : continues A read ps n j := e
      exact ⟨by simp [Bool.not_eq_true _ |>.mp u,(room eh).1.ne'],by rw [if_neg u];exact eh⟩
theorem off_success (A : Judge) (k : Nat) (l r : PSt) (read : IdPair → Ans) (future : List IdPair) :
    ∀ (ps : List IdPair) (n j : Nat),
    (∀ p ∈ ps, h (c.ask k 0 0 (l.at' p.1) (r.at' p.2)) = read p) →
    continues A read (ps ++ future) n j →
    (∃ pair, evalWithAnswerFn h (offP c A k l r ps n j) = .inl (some pair)) ∨
    ∃ z, evalWithAnswerFn h (offP c A k l r ps n j) = .inr (n-ps.length,z) ∧
      continues A read future (n-ps.length) z
  | [], n,j,_,e => Or.inr ⟨j,rfl,e⟩
  | p::ps,n,j,f,e => by
    rw [List.cons_append] at e
    rw [offP,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,f p List.mem_cons_self]
    by_cases yes : A.ok (read p) = true
    · rw [if_pos yes]; exact Or.inl ⟨_,rfl⟩
    · obtain ⟨t,u⟩ := refusal e yes
      rw [if_neg yes,if_neg (by rw [t];decide)]
      have v := off_success A k l r read future ps (n-1) (A.left j (read p))
        (fun i hi => f i (List.mem_cons_of_mem _ hi)) u
      rw [List.length_cons,show n-(ps.length+1) = n-1-ps.length by omega]
      exact v
#print axioms off_success
end
end Alias29.Images.FieldTree.Sr.SearchP
