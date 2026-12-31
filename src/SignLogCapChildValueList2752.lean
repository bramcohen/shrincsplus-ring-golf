import SignLogCapChildPairDisc2752
import SignLogOwnerNumber2752

/-! See docs/reduction/SignLogCapChildTipSelectors2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.TipRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel lowBits stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {Q V : Type} {e : Atom ↪ Q} {z : Q → Ans} {s : Shape} {m n : Nat}

open PairOrder (atPair)

structure Shows (xs : List V) (n : Nat) (f : Nat → V) : Prop where
  size : xs.length = n
  read : ∀ i (h : i < xs.length), xs[i] = f i

variable {xs ys : List V} {f g : Nat → V}

theorem Shows.map {W : Type} (a : Shows xs n f) (D : V → W) :
    Shows (xs.map D) n (fun i => D (f i)) := by
  refine ⟨by rw [List.length_map,a.size],?_⟩
  intro i hi
  rw [List.getElem_map,a.read]

theorem Shows.pairs (a : Shows xs m f) (b : Shows ys m g) (le : m ≤ 25) (lim : n ≤ m*m) :
    Shows ((ShrincsGolfCandidate.Match.disc (fun _ _ => true) xs ys (stopStep xs ys)).take n)
      n (fun i => (f (atPair i).1,g (atPair i).2)) := by
  rw [PairOrder.square (f 0) xs ys a.size b.size]
  refine ⟨by rw [List.length_take,List.length_map,PairOrder.size,Nat.min_eq_left lim],?_⟩
  intro i hi
  have h : i < m*m := by
    rw [List.length_take,List.length_map,PairOrder.size] at hi
    omega
  have coords := PairOrder.livePair le h
  have l : (atPair i).1 < xs.length := by rw [a.size]; exact coords.1
  have r : (atPair i).2 < ys.length := by rw [b.size]; exact coords.2
  rw [List.getElem_take,List.getElem_map,PairOrder.readPair le,PairOrder.values,
    PairOrder.readLive _ xs l,PairOrder.readLive _ ys r,a.read,b.read]

def Gives (M : TreeModel Q V) (z : Q → Ans) (n : Nat) (f : Nat → V) :=
  ∀ xs, M.evalPhys z = some xs → Shows xs n f

theorem Gives.congr {M : TreeModel Q V} (a : Gives M z n f)
    (eq : ∀ i, i < n → f i = g i) : Gives M z n g := by
  intro xs hit
  have out := a xs hit
  exact ⟨out.size,fun i hi => (out.read i hi).trans (eq i (by rw [← out.size]; exact hi))⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.TipRead
end
