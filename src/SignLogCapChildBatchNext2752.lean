import SignLogCapChildFilter2752
import SignLogCapChildSuspend2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
set_option maxHeartbeats 1400000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep stopStep emitHalfStep_le
le_disc_emitHalfStep disc_lt_of_lt_emitHalfStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinValue nextJoin)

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
end

section
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep stopStep emitHalfStep_le newp_even_eq newp_odd_eq
le_disc_emitHalfStep disc_lt_of_lt_emitHalfStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel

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
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep stopStep emitHalfStep_le newp_even_eq newp_odd_eq
le_disc_emitHalfStep disc_lt_of_lt_emitHalfStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinValue)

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
end

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
