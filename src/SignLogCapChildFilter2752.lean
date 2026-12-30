import SignLogCapChildRowRun2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Suspension invariant". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem filteredFirst {α : Type} (p : α → Bool) {xs rest : List α} {y : α}
    (head : xs.filter p = y :: rest) :
    ∃ r, ∃ hr : r < xs.length, xs[r] = y ∧ p y = true ∧
      (∀ i (hi : i < r), p (xs[i]'(lt_trans hi hr)) ≠ true) ∧
      (xs.drop (r+1)).filter p = rest := by
  induction xs with
  | nil => simp at head
  | cons x xs ih =>
    by_cases yes : p x = true
    · rw [List.filter_cons_of_pos yes,List.cons.injEq] at head
      obtain ⟨rfl,rfl⟩ := head
      exact ⟨0,by simp,rfl,yes,fun _ hi => by omega,rfl⟩
    · rw [List.filter_cons_of_neg yes] at head
      obtain ⟨r,hr,e,hit,skip,tail⟩ := ih head
      refine ⟨r+1,by simpa using hr,by simpa using e,hit,?_,?_⟩
      · intro i hi
        cases i with
        | zero => exact yes
        | succ i => simpa using skip i (by omega)
      · simpa only [List.drop_succ_cons] using tail

def sameTag (m : Nat) (x y : RowLabel) : Bool := decide (x.val % m = y.val % m)

structure Tagged (s : MachineState) (j n k m : Nat) (x : RowLabel) (ys : List RowLabel) : Prop where
  length : ys.length = count n-k
  active : (TopSeek.label s (drawn s j n)).toNat = x.val % m
  others : ∀ i (hi : i < ys.length),
    (TopSeek.label s (partner s j n (k+i))).toNat = ys[i].val % m

variable {s : MachineState} {j n k i m r : Nat} {x y : RowLabel} {ys rest : List RowLabel}

theorem Tagged.test (a : Tagged s j n k m x ys) (hi : i < ys.length) :
    equal s j n (k+i) ↔ sameTag m x ys[i] = true := by
  rw [sameTag,decide_eq_true_eq,← a.active,← a.others i hi]
  exact ⟨fun e => congrArg BitVec.toNat e,BitVec.eq_of_toNat_eq⟩

theorem Tagged.hit (a : Tagged s j n k m x ys)
    (head : ys.filter (sameTag m x) = y :: rest) :
    ∃ r, ∃ hr : r < ys.length, ys[r] = y ∧ k+r < count n ∧
      missed s j n k r ∧ equal s j n (k+r) ∧
      (ys.drop (r+1)).filter (sameTag m x) = rest := by
  obtain ⟨r,hr,e,hit,skip,tail⟩ := filteredFirst _ head
  have := a.length
  refine ⟨r,hr,e,by omega,?_,(a.test hr).mpr (by rw [e]; exact hit),tail⟩
  exact fun i hi bad => skip i hi ((a.test (lt_trans hi hr)).mp bad)

theorem Tagged.exhausted (a : Tagged s j n k m x ys)
    (none : ys.filter (sameTag m x) = []) : missed s j n k (count n-k) := by
  intro i hi bad
  have lt : i < ys.length := by rw [a.length]; exact hi
  have mem := List.mem_filter.mpr ⟨List.getElem_mem lt,(a.test lt).mp bad⟩
  rw [none] at mem
  exact List.not_mem_nil mem

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
