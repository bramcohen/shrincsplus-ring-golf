import HT3LoopCost2752

/-! Extract the fresh-pointer subsequence from the complete pre-filter
list. Filtering does not modify any record's final TWIN field. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid)
open TopBatch.Next (Entries Action)
set_option maxRecDepth 5500
set_option maxHeartbeats 1050000

variable {im : Image} {b : Word} {s t : MachineState} {g : Layout}
variable {p m n i j k q : Nat} {xs ys : Items} {c : ExecCost}

def freshPtrs (g : Layout) (xs : Items) :=
  (xs.map Prod.fst).filter (fun x => decide (g.a+32*g.r ≤ x))

def addresses (g : Layout) : Nat → Nat → List Nat
  | _, 0 => []
  | n, k+1 => (g.a+32*n) :: addresses g (n+1) k

@[simp] theorem addresses_length (g : Layout) (n k : Nat) : (addresses g n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [addresses,List.length_cons,ih]

theorem old (act : Action g s xs i j ys k) : freshPtrs g ys = freshPtrs g xs := by
  cases act with
  | @reuse u r _ _ lt _ _ =>
    have small : ¬ (g.a+32*g.r ≤ g.a+32*r) := by omega
    simp [freshPtrs,TopBatch.Next.extend,TopBatch.singleton,small]
  | _ => rfl

theorem History.order (tr : History im b g p m n s xs t ys c) (le : g.r ≤ n) :
    freshPtrs g ys = freshPtrs g xs ++ addresses g n c.blocks := by
  induction tr with
  | finish => simp [addresses]
  | turn _ _ _ act _ ih => simpa only [old act,ExecCost.add,Nat.zero_add] using ih le
  | @insert n i j k s u t xs ys c _ _ _ _ _ _ _ _ _ ih =>
    have step : freshPtrs g (refresh u xs (g.a+32*n)) = freshPtrs g xs ++ [g.a+32*n] := by
      have ge : g.a+32*g.r ≤ g.a+32*n := by omega
      simp only [freshPtrs,refresh_pointers,List.filter_append]
      simp [ge]
    rw [ih (by omega),step]
    simp only [ExecCost.add,Nat.zero_add,Nat.add_comm 1 c.blocks,addresses,
      List.append_assoc,List.cons_append,List.nil_append]

def Current (g : Layout) (t : MachineState) (ys : Items) :=
  ∀ ptr val, (ptr,val) ∈ ys →
    g.a ≤ ptr ∧ Valid (ptr+28) ∧ ptr+32 ≤ g.d ∧ read t (ptr+28) = val

theorem final_flags (e : Entries g s q xs)
    (keep : ∀ z, Valid z → g.a ≤ z → z < g.d → read t z = read s z) :
    Current g t xs := by
  induction xs generalizing q with
  | nil => intro x y mem; cases mem
  | cons item xs ih =>
    obtain ⟨a,f⟩ := item
    obtain ⟨_,lo,valid,hi,eq,rest⟩ := e
    intro ptr val mem
    rcases List.mem_cons.mp mem with eq' | later
    · cases eq'
      exact ⟨lo,valid,hi,(keep _ valid (by omega) (by omega)).trans eq⟩
    · exact ih rest ptr val later

theorem History.current (tr : History im b g p m n s xs t ys c) : Current g t ys := by
  induction tr with
  | finish _ ready _ _ done =>
    have := g.frame.2.2
    have := g.children.2
    exact final_flags ready.output (fun z ok l h => done.words z ok (by omega) (.inl h))
  | turn _ _ _ _ _ ih => exact ih
  | insert _ _ _ _ _ _ _ _ _ ih => exact ih

#print axioms History.order
#print axioms History.current
end Alias29.U2752.HT3.Loop
