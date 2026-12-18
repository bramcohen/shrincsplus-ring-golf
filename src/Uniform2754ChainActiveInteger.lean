import Uniform2754ChainActiveMasks
import Uniform2754ChainActiveTotals
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
attribute [local instance] kindFinite

def scalar (sw sh : Bool) (d : Fin 4) (S : Finset ℕ) (c y : Kind) (r : Paired.Choice) : ℕ :=
  if output r=y then (∏ e ∈ S, if (r.run.atSlot e).central then 0 else 1) * unitCost sw sh d c r else 0

theorem scalarEq (sw sh : Bool) (d : Fin 4) (S : Finset ℕ) (c y : Kind) (r : Paired.Choice) :
    (scalar sw sh d S c y r:ℚ) = charge sw sh d S c y r := by
  simp [scalar,charge,ChainBins.skip,Nat.cast_prod]

abbrev Integral := Finset ℕ → ℕ → ℕ → ℕ → ℤ

def ints {J : Type} [Fintype J] [DecidableEq J] (u b : ℕ) (s : J → Kind)
    (sw sh : Bool) (d : Fin 4) : Integral :=
  fun S a c j =>
    ∑ y : J → Kind, if population y .one=a ∧ population y .two=c then
      ∑ t ∈ _root_.Alias29.Transform.box (ChainMask.top (Paths.cap b)),
        ChainMask.weight (Paths.cap b) (Paths.vec b) (fun f => bin (Paths.radix b) f j) t *
          ((∏ x, ∑ k : Options u b (s x),
            ChainMask.column (Paths.cap b) (Paths.vec b) (channel (move k).run) t *
              scalar sw sh d S (s x) (y x) (move k) : ℕ):ℤ)
    else 0

def signed (size n : ℕ) (I : Integral) (a c j : ℕ) : ℤ :=
  let f := fun S => I S a c j
  if 0<n ∧ 0<size-a-c then
    f ∅ - f {1} - f {2} - f {3} + f {1,2} + f {1,3} + f {2,3} - f {1,2,3}
  else 0

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

def grid (u b : ℕ) (s : H → Kind) (P : Finset H) (sw sh : Bool) (d : Fin 4) :=
  ints u b (fun x : ↥P => s x.val) sw sh d

theorem sweepCast (u b : ℕ) (s : H → Kind) (P : Finset H) (sw sh : Bool) (d : Fin 4)
    (S : Finset ℕ) (a c j : ℕ) :
    (grid u b s P sw sh d S a c j:ℚ) = sweep u b s P sw sh d S a c j := by
  simp [grid,ints,sweep,transformed,Int.cast_sum,Nat.cast_prod,Nat.cast_sum,scalarEq]

theorem signedEq (u b : ℕ) (s : H → Kind) (P : Finset H) (sw sh : Bool) (d : Fin 4)
    {n m : ℕ} (hn : centers s P=n) (hm : P.card=n+m) (a c j : ℕ) :
    signed P.card n (grid u b s P sw sh d) a c j =
      (matrix u b s P sw sh d a c (j+1):ℤ) := by
  have eq := retainedEq u b s P sw sh d hn hm a c j
  have h : (signed P.card n (grid u b s P sw sh d) a c j:ℚ) =
      (matrix u b s P sw sh d a c (j+1):ℚ) := by
    rw [←eq]
    simp [signed,retainedBill,signs,sweepCast]
  exact_mod_cast h

theorem totalEq (u b : ℕ) (s : H → Kind) (P : Finset H)
    (sw sh : Bool) (d : Fin 4) (a c : ℕ) :
    (∑ j ∈ range 12, grid u b s P sw sh d ∅ a c j) =
      ((matrix u b s P sw sh d a c 0 + ∑ j ∈ range 12, matrix u b s P sw sh d a c (j+1):ℕ):ℤ) := by
  have h : ((∑ j ∈ range 12, grid u b s P sw sh d ∅ a c j:ℤ):ℚ) =
      ((matrix u b s P sw sh d a c 0 + ∑ j ∈ range 12, matrix u b s P sw sh d a c (j+1):ℕ):ℚ) := by
    rw [matrixTotal]
    simp [Int.cast_sum,sweepCast,sweepEq,Nat.cast_sum]
  exact_mod_cast h

#print axioms signedEq
#print axioms totalEq
end
end Uniform2754.ChainActive
