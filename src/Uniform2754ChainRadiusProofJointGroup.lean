import Uniform2754ChainRadiusProofJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint
open Polynomial

structure Group where
  n : ℕ
  enter : ℕ
  unit : ℕ
  age : ℕ
  lane : ℕ

def remGroup (c : Group) (i : ℕ) : PoolBlock := ⟨c.n-i,c.unit,c.age⟩

def jointSweep : List Group → (ℕ → List PoolBlock → ℚ) → ℚ
  | [],F => F 0 []
  | c::cs,F => ∑ i ∈ range (c.n+1),(c.n.choose i : ℚ) *
      ((c.enter : ℚ)^i * jointSweep cs (fun a L => F (c.lane*i+a) (remGroup c i::L)))

def jointSeries (b : ℕ) : List Group → ℕ[X]
  | [] => 1
  | c::cs => (Polynomial.C c.enter * Polynomial.X^c.lane +
      (Polynomial.C c.unit * Polynomial.X^(b+c.age) + 1))^c.n * jointSeries b cs

def jointPack (b R : ℕ) (cs : List Group) :=
  (cs.map fun c => (c.enter * R^c.lane + (c.unit * R^(b+c.age)+1))^c.n).prod

theorem jointEval (b R : ℕ) (cs : List Group) :
    (jointSeries b cs).eval R = jointPack b R cs := by
  induction cs with
  | nil => simp [jointSeries,jointPack]
  | cons c cs ih =>
    rw [jointSeries,eval_mul,ih]
    simp [jointPack,eval_pow]

theorem jointMoments (b : ℕ) (cs : List Group) (P : ℕ[X]) (k : ℕ) :
    jointSweep cs (fun a L => (((P * series (L.map (terms b)) * Polynomial.X^a).coeff k):ℚ)) =
    (((P * jointSeries b cs).coeff k) : ℚ) := by
  induction cs generalizing P with
  | nil => simp [jointSweep,jointSeries,series]
  | cons c cs ih =>
    rw [jointSweep,jointSeries,add_pow,sum_mul,mul_sum,finsetSum_coeff,Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    let V : ℕ[X] := (Polynomial.C c.unit * Polynomial.X^(b+c.age)+1)^(c.n-i)
    let W := P * V * Polynomial.X^(c.lane*i)
    have step : P * (((Polynomial.C c.enter * Polynomial.X^c.lane : ℕ[X]) ^ i *
        V * (c.n.choose i : ℕ[X])) * jointSeries b cs) =
        Polynomial.C (c.n.choose i) * (Polynomial.C (c.enter^i) * (W * jointSeries b cs)) := by
      unfold W
      rw [mul_pow,←pow_mul,map_pow,
        show Polynomial.C (c.n.choose i : ℕ) = ((c.n.choose i : ℕ):ℕ[X]) from Polynomial.C_eq_natCast _]
      ring
    have slot (x : ℕ) (L : List PoolBlock) :
        P * series ((remGroup c i::L).map (terms b)) * Polynomial.X^(c.lane*i+x) =
        W * series (L.map (terms b)) * Polynomial.X^x := by
      rw [List.map_cons,series,pow_add]
      unfold W V
      simp only [terms,remGroup]
      ring
    rw [step,coeff_C_mul,coeff_C_mul]
    simp only [slot,Nat.cast_mul,Nat.cast_pow,ih W]

theorem jointRead (b R : ℕ) (cs : List Group) (k : ℕ)
    (safe : jointPack b 1 cs < R) :
    jointSweep cs (fun a L => Assignment.aggregate (L.map blocks)
      (fun x y => (2048:ℚ)^x * if b*x+y+a=k then 1 else 0)) =
      (_root_.Uniform2754.Small.Packed.limb R (jointPack b R cs) k : ℚ) := by
  rw [←jointEval,_root_.Uniform2754.Small.Packed.polynomial_limb _ _ (by rw [jointEval];exact safe)]
  have fact (a : ℕ) (L : List PoolBlock) :
      Assignment.aggregate (L.map blocks) (fun x y => (2048:ℚ)^x * if b*x+y+a=k then 1 else 0) =
      (((1 * series (L.map (terms b)) * Polynomial.X^a).coeff k):ℚ) := by
    rw [transform b L (fun x => if x+a=k then 1 else 0),one_mul,coeff_mul_X_pow']
    split
    · rename_i h
      have e : (fun x : ℕ => if x+a=k then (1:ℚ) else 0) =
          (fun x => if x=k-a then 1 else 0) := by
        funext x;split_ifs <;> first | rfl | omega
      rw [e,moments]
    rename_i h
    have z : (fun x : ℕ => if x+a=k then (1:ℚ) else 0) =
        (fun x => (0:ℚ) * (1:ℚ)) := by
      funext x;rw [if_neg (by omega),zero_mul]
    rw [z,scalar _ 0 (fun _ => 1),zero_mul,Nat.cast_zero]
  simp only [fact]
  rw [jointMoments,one_mul]

#print axioms jointRead
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
