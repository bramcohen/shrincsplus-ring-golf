import SignLogCapChildBatchStart2752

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

variable {M m n cap : Nat} {xs ys zs rest result : List RowLabel}
  {x y : RowLabel} {h : Hash} {hdr pos : Word}

theorem Batch.next (a : Batch M xs ys m n x zs)
    (head : zs.filter (sameTag M x) = y :: rest)
    (eq : result = ((disc (sameTag M) xs ys (stopStep xs ys)).take cap).map (joinValue h hdr pos))
    (live : m+1 < result.length) {tail : List RowLabel}
    (remaining : tail.filter (sameTag M x) = rest) :
    Batch M xs ys (m+1) n x tail := by
  obtain ⟨atStep,_,suffix⟩ := a.hit head eq (by omega)
  rw [eq,List.length_map,List.length_take] at live
  have seen : m+1 < (disc (sameTag M) xs ys (stopStep xs ys)).length := by omega
  have progress := Uniform2752.GiveUp.LogRows.Orders.NextDemand.progress (sameTag M) xs ys seen
  exact ⟨seen,atStep.le,by omega,by rw [suffix,remaining]⟩

theorem Batch.restart (a : Batch M xs ys m n x zs)
    (empty : zs.filter (sameTag M x) = []) :
    ∃ x' zs', Batch M xs ys m (n+1) x' zs' ∧ zs'.length = count (n+1) ∧
      (((n+1)%2 = 0 ∧ xs[(n+1)/2]? = some x' ∧ zs' = ys.take ((n+1)/2)) ∨
       ((n+1)%2 = 1 ∧ ys[(n+1)/2]? = some x' ∧ zs' = xs.take ((n+1)/2+1))) :=
  Batch.fresh a.live a.prior (a.advance empty)

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
