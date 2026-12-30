import SignLogCapChildFilter2752
import SignLogCapChildSuspend2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Suspension invariant". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep stopStep emitHalfStep_le
  le_disc_emitHalfStep disc_lt_of_lt_emitHalfStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinValue nextJoin)
set_option autoImplicit false
set_option maxHeartbeats 1400000

def drawPair (n : Nat) (x y : RowLabel) := if n%2 = 0 then (x,y) else (y,x)

structure Batch (M : Nat) (xs ys : List RowLabel) (m n : Nat)
    (x : RowLabel) (zs : List RowLabel) : Prop where
  live : m < (disc (sameTag M) xs ys (stopStep xs ys)).length
  prior : emitHalfStep (sameTag M) xs ys m ≤ n+1
  active : n < emitHalfStep (sameTag M) xs ys (m+1)
  suffix : (newp (sameTag M) xs ys n).drop (m - (disc (sameTag M) xs ys n).length) =
    (zs.filter (sameTag M x)).map (drawPair n x)

variable {M m n cap : Nat} {xs ys zs rest result : List RowLabel}
  {x y : RowLabel} {h : Hash} {hdr pos : Word}

theorem Batch.advance (batch : Batch M xs ys m n x zs)
    (empty : zs.filter (sameTag M x) = []) :
    n+1 < emitHalfStep (sameTag M) xs ys (m+1) := by
  have suffix := batch.suffix
  rw [empty,List.map_nil] at suffix
  have remaining := congrArg List.length suffix
  rw [List.length_drop,List.length_nil] at remaining
  have prev := disc_lt_of_lt_emitHalfStep _ _ _ batch.active
  have last := emitHalfStep_le (sameTag M) xs ys (m+1)
  by_contra! bad
  have len : (disc (sameTag M) xs ys (n+1)).length ≤ m := by
    rw [disc,List.length_append]
    omega
  have upper := (disc_prefix (sameTag M) xs ys bad).length_le
  have next := le_disc_emitHalfStep (sameTag M) xs ys (m := m+1) batch.live
  omega

theorem Batch.hit (batch : Batch M xs ys m n x zs)
    (head : zs.filter (sameTag M x) = y :: rest)
    (eq : result = ((disc (sameTag M) xs ys (stopStep xs ys)).take cap).map (joinValue h hdr pos))
    (live : m < result.length) :
    emitHalfStep (sameTag M) xs ys (m+1) = n+1 ∧
    result[m] = joinValue h hdr pos (drawPair n x y) ∧
    (newp (sameTag M) xs ys n).drop (m+1 - (disc (sameTag M) xs ys n).length) =
      rest.map (drawPair n x) := by
  have suffix := batch.suffix
  rw [head,List.map_cons] at suffix
  have remaining := congrArg List.length suffix
  rw [List.length_drop,List.length_cons] at remaining
  have prev := disc_lt_of_lt_emitHalfStep _ _ _ batch.active
  have whenHit : emitHalfStep (sameTag M) xs ys (m+1) = n+1 := by
    have lower := batch.active
    by_contra ne
    have bad := disc_lt_of_lt_emitHalfStep (sameTag M) xs ys (u := n+1) (m := m+1) (by omega)
    rw [disc,List.length_append] at bad
    omega
  obtain ⟨q,v,atStep,_,atIndex,value⟩ := nextJoin eq live
  have qn : q = n := by omega
  subst q
  have first := congrArg (fun l => l[0]?) suffix
  simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero,atIndex,
    Option.some.injEq] at first
  refine ⟨whenHit,by rw [value,first],?_⟩
  rw [show m+1 - (disc (sameTag M) xs ys n).length =
    m - (disc (sameTag M) xs ys n).length + 1 by omega,← List.drop_drop,suffix]
  rfl

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
