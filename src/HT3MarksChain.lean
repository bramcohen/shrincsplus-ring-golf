import HT3MarksRound

/-! All the marks of one chain, including the initial node and the
endpoint. The retained slots are read at the end of execution. -/

namespace Alias29.U2752.Signer.HT3Marks
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open HT3Disclose (Stored stored_iff)

variable {s t u : MachineState} {f d k n j : Nat} {x : Node} {es xs : List Node} {h : Hash}

structure Marks (s : MachineState) (f d k n : Nat) (xs : List Node) : Prop where
  size : xs.length = n+1
  saved : ∀ i ≤ n, Stored s (LeafMark.index f d (k+i)) (xs.getD i 0)
  endpoint : End s d (xs.getLastD 0)

private theorem cons (tail : Marks t f d (k+1) n xs)
    (head : Stored t (LeafMark.index f d k) x) : Marks t f d k (n+1) (x::xs) := by
  refine ⟨by rw [List.length_cons,tail.size], ?_, ?_⟩
  · rintro (_|i) hi
    · exact head
    · rw [List.getD_cons_succ,show k + (i+1) = k+1+i by omega]
      exact tail.saved i (by omega)
  · have eq : (x::xs).getLastD 0 = xs.getLastD 0 := by
      have len := tail.size
      cases xs with
      | nil => cases len
      | cons => rfl
    rw [eq]
    exact tail.endpoint

theorem suffix (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (h : Hash) (stop : k+n = LeafMark.last d) :
    ∃ t, Retained.Range h s t (LeafMark.index f d k) (LeafMark.index f (d+1) 0)
      (Fold.total (Retained.price d) k n + 15) ∧
      Marks t f d k n (evalWithAnswerFn h (Top.chain f d es k n x)) := by
  induction n generalizing s k x with
  | zero =>
    rw [Nat.add_zero] at stop
    subst k
    obtain ⟨t,range,stored,endpoint⟩ := terminal a hf hd h
    refine ⟨t,range,rfl,?_,endpoint⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact stored
  | succ n ih =>
    obtain ⟨u,su,next,stored⟩ := round a hf hd (by omega) h
    obtain ⟨t,ut,tail⟩ := ih next (by omega)
    refine ⟨t,(su.trans ut).cast rfl rfl (Nat.add_assoc _ _ _).symm,?_⟩
    simp only [Top.chain,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    refine cons tail (stored_iff.mpr ?_)
    rw [ut.keep _ (by unfold LeafMark.index; omega)]
    exact stored_iff.mp stored

/-- Reuse the exact end state and cost of the original leaf loop. -/
theorem on_chain (q : LeafAll.Chain .sign h s u f n d t)
    (hf : f < 412) (hd : d < 22) (ctx : Context t f d es)
    (node : NodeRegs t .x13 .x14 .x15 x) :
    Marks u f d 0 (LeafMark.last d)
      (evalWithAnswerFn h (Top.chain f d es 0 (Top.width d - 1) x)) := by
  obtain ⟨v,range,saved⟩ := suffix ⟨q.ready,ctx,node⟩ hf hd h (Nat.zero_add _)
  have cost : Fold.total (Retained.price d) 0 (LeafMark.last d) + 15 =
      LeafAll.instr .sign d := by
    rw [LeafAll.instr, dif_pos hd]
    exact Retained.prices ⟨d,hd⟩
  rw [cost] at range
  have body : Retained.Trace h t u (LeafAll.instr .sign d) := ⟨_,_,q.body⟩
  have eq := range.trace.unique body
  subst v
  rw [← HT3Disclose.last_eq]
  exact saved

#print axioms suffix
#print axioms on_chain
end Alias29.U2752.Signer.HT3Marks
