import SignLogCapChildBatchNext2752
import SignOwnerLazyRow

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Suspension invariant". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
set_option autoImplicit false
set_option maxHeartbeats 1300000

structure ScanSuffix (value : Nat → Nat → RowLabel) (j n k : Nat)
    (x : RowLabel) (zs : List RowLabel) : Prop where
  seen : k ≤ count n
  len : zs.length = count n-k
  drawnEq : value (source j n) (n/2) = x
  peerEq : ∀ r (hr : r < zs.length), value (peer j n) (k+r) = zs[r]

variable {value : Nat → Nat → RowLabel} {j n k r M m : Nat}
  {xs ys zs : List RowLabel} {x : RowLabel}

theorem ScanSuffix.advance (a : ScanSuffix value j n k x zs) (hr : r < zs.length) :
    ScanSuffix value j n (k+r+1) x (zs.drop (r+1)) := by
  have len := a.len
  refine ⟨by omega,by rw [List.length_drop]; omega,a.drawnEq,?_⟩
  intro q hq
  rw [List.length_drop] at hq
  rw [List.getElem_drop,show k+r+1+q = k+(r+1+q) by omega]
  exact a.peerEq _ (by omega)

def LabelList (value : Nat → Nat → RowLabel) (j : Nat) (xs : List RowLabel) : Prop :=
  ∀ i x, xs[i]? = some x → value j i = x

theorem LabelList.prefixEq (a : LabelList value j xs) (hr : r < (xs.take n).length) :
    value j r = (xs.take n)[r] := by
  have bound := hr
  rw [List.length_take] at bound
  apply a
  rw [List.getElem_take,List.getElem?_eq_getElem (by omega)]

theorem ScanSuffix.fresh (left : LabelList value (2*j) xs) (right : LabelList value (2*j+1) ys)
    (live : m < (disc (sameTag M) xs ys (stopStep xs ys)).length)
    (lo : emitHalfStep (sameTag M) xs ys m ≤ n)
    (hi : n < emitHalfStep (sameTag M) xs ys (m+1)) :
    ∃ x zs, Batch M xs ys m n x zs ∧ ScanSuffix value j n 0 x zs := by
  obtain ⟨x,zs,b,len,h⟩ := Batch.fresh live lo hi
  refine ⟨x,zs,b,by omega,by omega,?_,?_⟩
  · rcases h with ⟨even,hx,_⟩|⟨odd,hx,_⟩
    · rw [source,even,Nat.add_zero]
      exact left _ _ hx
    · rw [source,odd]
      exact right _ _ hx
  · intro r hr
    rcases h with ⟨even,_,rfl⟩|⟨odd,_,rfl⟩
    · rw [peer,even,Nat.zero_add]
      exact right.prefixEq hr
    · rw [peer,odd,Nat.zero_add]
      exact left.prefixEq hr

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
