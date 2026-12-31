import SignLogCapChildBatch2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Suspension invariant". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep stopStep emitHalfStep_le newp_even_eq newp_odd_eq
  le_disc_emitHalfStep disc_lt_of_lt_emitHalfStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinValue nextJoin)
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {M m n k : Nat} {xs ys : List RowLabel}

theorem sameTag_flip (M : Nat) (x : RowLabel) :
    (fun y => sameTag M y x) = sameTag M x := by
  funext y
  simp only [sameTag,eq_comm (a := y.val % M) (b := x.val % M)]

theorem Batch.fresh (live : m < (disc (sameTag M) xs ys (stopStep xs ys)).length)
    (lo : emitHalfStep (sameTag M) xs ys m ≤ n)
    (hi : n < emitHalfStep (sameTag M) xs ys (m+1)) :
    ∃ x zs, Batch M xs ys m n x zs ∧ zs.length = count n ∧
      ((n%2 = 0 ∧ xs[n/2]? = some x ∧ zs = ys.take (n/2)) ∨
       (n%2 = 1 ∧ ys[n/2]? = some x ∧ zs = xs.take (n/2+1))) := by
  have size := Uniform2752.GiveUp.LogRows.Orders.NextDemand.gap (sameTag M) xs ys lo hi live.le
  have below := hi.trans_le (emitHalfStep_le (sameTag M) xs ys (m+1))
  unfold stopStep at below
  rcases show (∃ k, n = 2*k) ∨ (∃ k, n = 2*k+1) by
    by_cases h : n%2 = 0
    · exact .inl ⟨n/2,by omega⟩
    · exact .inr ⟨n/2,by omega⟩ with ⟨k,rfl⟩|⟨k,rfl⟩
  · have hx : k < xs.length := by omega
    refine ⟨xs[k],ys.take k,⟨live,by omega,hi,?_⟩,?_,.inl ⟨by omega,?_,?_⟩⟩
    · rw [size,Nat.sub_self,List.drop_zero,newp_even_eq _ _ _ hx]
      unfold drawPair
      simp only [show 2*k%2 = 0 by omega,if_true]
    · rw [List.length_take,count]; omega
    · rw [show 2*k/2 = k by omega,List.getElem?_eq_getElem hx]
    · rw [show 2*k/2 = k by omega]
  · have hy : k < ys.length := by omega
    refine ⟨ys[k],xs.take (k+1),⟨live,by omega,hi,?_⟩,?_,.inr ⟨by omega,?_,?_⟩⟩
    · rw [size,Nat.sub_self,List.drop_zero,newp_odd_eq _ _ _ hy,sameTag_flip]
      unfold drawPair
      simp only [if_neg (by omega : ¬ (2*k+1)%2 = 0)]
    · rw [List.length_take,count]; omega
    · rw [show (2*k+1)/2 = k by omega,List.getElem?_eq_getElem hy]
    · rw [show (2*k+1)/2 = k by omega]

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
