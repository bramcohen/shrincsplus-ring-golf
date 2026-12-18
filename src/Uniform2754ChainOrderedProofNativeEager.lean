import Uniform2754ChainOrderedProofNativeRoute
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census


open Reentry.Uniform2754.HighSource



open Reentry.Partial Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Cover
namespace Moments


variable {A : Type} [CommSemiring A]

def reduceNat (n : ℕ) (f : ℕ → A) : A :=
  match 1+n with
  | 0 => f 0
  | k+1 => f k

def reduceInt (x : ℤ) (f : ℤ → A) : A :=
  match x with
  | .ofNat n => reduceNat n (fun k => f (.ofNat k))
  | .negSucc n => reduceNat n (fun k => f (.negSucc k))

theorem reduced (x : ℤ) (f : ℤ → A) : reduceInt x f=f x := by
  have g (n : ℕ) (h : ℕ → A) : reduceNat n h=h n := by
    unfold reduceNat; rw [Nat.add_comm 1]
  cases x <;> simp only [reduceInt,g]

def share (h cap : ℕ) (f : ℕ → ℕ → A) : ℕ → ℤ → ℤ → A
  | 0,_,r => if r=size h then 1 else 0
  | n+1,l,r => ((List.range cap).map fun i => if Cover.legal h l r i then
      f n i * reduceInt r (fun a => reduceInt (R h i (tile h r i).2) (share h cap f n a)) else 0).sum

theorem shareEq (h cap : ℕ) (f : ℕ → ℕ → A) (n : ℕ) (l r : ℤ) :
    share h cap f n l r=recurse h cap f n l r := by
  induction n generalizing l r with
  | zero => rw [share,recurse]
  | succ n ih =>
    rw [share,recurse,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    simp only [reduced,ih]

def gathered (p : Fin 44) (d : ℕ) (f : ℕ → ℕ → A) :=
  share (span p.val) (min (span p.val) (d-1)) f d (-1) 0

theorem gatherEq (p : Fin 44) (d : ℕ) (f : ℕ → ℕ → A) : total p d f=gathered p d f := by
  rw [total,gathered,shareEq]

#print axioms gatherEq
end Moments
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
