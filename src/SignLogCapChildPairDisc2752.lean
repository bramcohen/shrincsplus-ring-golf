import SignLogCapChildPairOrder2752

/-! See docs/reduction/SignLogCapChildTipSelectors2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.PairOrder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open ShrincsGolfCandidate.Match (disc newp)
open Alias29.Shortage (Ans)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {V : Type} {i j m n d : Nat}

def read (v : V) (xs : List V) (i : Nat) := xs.getD i v

theorem readLive (v : V) (xs : List V) (hi : i < xs.length) :
    read v xs i = xs[i] := by
  rw [read,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rfl

theorem readTake (v : V) (xs : List V) (hi : i ≤ xs.length) :
    xs.take i = (List.range i).map (read v xs) := by
  refine List.ext_getElem (by simp [List.length_take,Nat.min_eq_left hi]) ?_
  intro k a b
  rw [List.getElem_take,List.getElem_map,List.getElem_range,readLive]

def values (v : V) (xs ys : List V) (p : Nat × Nat) :=
  (read v xs p.1,read v ys p.2)

theorem alternating (v : V) (xs ys : List V) (a : d ≤ xs.length) (b : d ≤ ys.length) :
    disc (fun _ _ => true) xs ys (2*d) = (pairs d).map (values v xs ys) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have l : d < xs.length := a
    have r : d < ys.length := b
    have even : newp (fun _ _ => true) xs ys (2*d) =
        ((List.range d).map (fun j => (d,j))).map (values v xs ys) := by
      rw [newp,if_pos (by omega),show 2*d/2 = d by omega,List.getElem?_eq_getElem l]
      simp [readTake v ys (le_of_lt r),values,readLive v xs l,Function.comp_def]
    have odd : newp (fun _ _ => true) xs ys (2*d+1) =
        ((List.range (d+1)).map (fun i => (i,d))).map (values v xs ys) := by
      rw [newp,if_neg (by omega),show (2*d+1)/2 = d by omega,List.getElem?_eq_getElem r]
      simp [readTake v xs a,values,readLive v ys r,Function.comp_def]
    rw [show 2*(d+1) = 2*d+1+1 by omega,disc,disc,ih (by omega) (by omega),
      even,odd,pairs,List.map_append,List.map_append]

theorem square (v : V) (xs ys : List V) (a : xs.length = m) (b : ys.length = m) :
    disc (fun _ _ => true) xs ys (stopStep xs ys) = (pairs m).map (values v xs ys) := by
  rw [show stopStep xs ys = 2*m by unfold stopStep; omega]
  exact alternating _ _ _ a.ge b.ge

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.PairOrder
end
