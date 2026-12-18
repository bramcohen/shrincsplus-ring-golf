import Uniform2754ChainRadiusProofJointShare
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
open Polynomial _root_.Uniform2754.Small.Packed

def polyCold (freq : Code → ℕ) :=
  jointSeries 29 ((coldGroups freq).map (setLane 1))

theorem laneCold (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    (m D : ℕ) : lanePrice (coldGroups freq) 0 m D =
      (((polyCold freq).coeff (29*D+m) : ℕ):ℚ) := by
  have fit : (polyCold freq).eval 1 < 2^128 := by
    rw [polyCold,jointEval]
    exact coldSize freq n
  have eq := polynomial_limb _ _ fit (29*D+m)
  rw [polyCold,jointEval] at eq
  exact congrArg (fun x : ℕ => (x:ℚ)) eq

def reverseTable (N : ℕ) (w : ℕ → ℕ) (R : ℕ) :=
  ∑ i ∈ range (N+1),w i * R^(N-i)

theorem packedDot (N : ℕ) (w : ℕ → ℕ) (p : ℕ[X]) (R : ℕ)
    (safe : (∑ i ∈ range (N+1),w i) * p.eval 1 < R) :
    (∑ i ∈ range (N+1),w i * p.coeff i) =
      limb R (reverseTable N w R * p.eval R) N := by
  let W (i : ℕ) : ℕ[X] := Polynomial.C (w i) * Polynomial.X^(N-i)
  let P := (∑ i ∈ range (N+1),W i) * p
  have ev (r : ℕ) : P.eval r = reverseTable N w r * p.eval r := by
    simp only [P,W,eval_mul,eval_finsetSum,eval_C,eval_pow,eval_X,reverseTable]
  have fit : P.eval 1 < R := by
    rw [ev]
    simpa [reverseTable] using safe
  rw [←ev,polynomial_limb P R fit N]
  simp only [P,sum_mul,finsetSum_coeff]
  refine sum_congr rfl fun i hi => ?_
  rw [show W i*p=Polynomial.C (w i)*(p*Polynomial.X^(N-i)) by unfold W;ring,coeff_C_mul,coeff_mul_X_pow']
  simp [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem packedCold (N : ℕ) (w : ℕ → ℕ) (freq : Code → ℕ) (R : ℕ)
    (n : mass freq (fun _ => 1) ≤ 28)
    (safe : (∑ i ∈ range (N+1),w i) * 2^128 ≤ R) (r : 0 < R) :
    (∑ i ∈ range (N+1),w i * (polyCold freq).coeff i) =
      limb R (reverseTable N w R * jointPack 29 R ((coldGroups freq).map (setLane 1))) N := by
  have fit : (polyCold freq).eval 1 < 2^128 := by
    rw [polyCold,jointEval]
    exact coldSize freq n
  have ok : (∑ i ∈ range (N+1),w i) * (polyCold freq).eval 1 < R := by
    rcases Nat.eq_zero_or_pos (∑ i ∈ range (N+1),w i) with h|h
    · simp [h,r]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left fit h) safe
  rw [packedDot N w _ R ok,polyCold,jointEval]

#print axioms packedCold
end Joint

namespace Joint

def coldPiece (b A : ℕ) (h : List Group) (q : List Group)
    (Y : ℕ → ℕ → Channel) (f : ℕ → ℚ) :=
  ∑ p ∈ range (min 25 b + 1),∑ t ∈ admissibleAges b A p,
    ∑ D ∈ range (b-p+1),∑ k ∈ range (D+1),
      f (29*(D-k)+(p-t)) *
      ((lanePrice h 1 t k - lanePrice q 1 t k) * Y p t false D k +
        lanePrice q 1 t k * Y p t true D k)

def coldWeights (b A : ℕ) (h : List Group) (q : List Group)
    (Y : ℕ → ℕ → Channel) (i : ℕ) :=
  coldPiece b A h q Y (fun j => if j=i then 1 else 0)

theorem coldEq (b A : ℕ) (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    (Y : ℕ → ℕ → Channel) :
    lookup b A freq Y = coldPiece b A (hotGroups freq) (quietGroups freq) Y
       (fun i => ((polyCold freq).coeff i:ℚ)) := by
  simp only [lookup,dotCost,coldPiece,lots,if_true,Bool.false_eq_true,if_false,laneCold freq n]
  refine sum_congr rfl fun p _ => sum_congr rfl fun t _ =>
    sum_congr rfl fun D _ => sum_congr rfl fun k _ => ?_
  ring

theorem coldLinear (b A : ℕ) (h q : List Group) (Y : ℕ → ℕ → Channel)
    (f : ℕ → ℚ) :
    coldPiece b A h q Y f =
      ∑ i ∈ range (29*b+1), f i * coldWeights b A h q Y i := by
  unfold coldWeights coldPiece
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun D hD => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have m : 29*(D-k)+(p-t) ∈ range (29*b+1) := by
    have := mem_range.mp hp
    have := mem_range.mp hD
    exact mem_range.mpr (by omega)
  simp [mul_ite,ite_mul,m]

#print axioms coldLinear
end Joint

namespace Joint
open _root_.Uniform2754.Small.Packed

def readPrice (b : ℕ) (w : ℕ → ℕ) (freq : Code → ℕ) (R : ℕ) :=
  limb R (reverseTable (29*b) w R * jointPack 29 R ((coldGroups freq).map (setLane 1))) (29*b)

theorem transfer (b A : ℕ) (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    (Y : ℕ → ℕ → Channel) (S R : ℕ) (s : 0 < S) (r : 0 < R)
    (w : ℕ → ℕ) (safe : (∑ i ∈ range (29*b+1), w i)*2^128 ≤ R)
    (pay : ∀ i ∈ range (29*b+1),
      coldWeights b A (hotGroups freq) (quietGroups freq) Y i * S ≤ (w i:ℚ)) :
    lookup b A freq Y ≤ (readPrice b w freq R : ℚ) / S := by
  rw [le_div_iff₀ (by positivity : (0:ℚ)<S),coldEq b A freq n Y,coldLinear,
    readPrice,←packedCold _ _ _ _ n safe r,sum_mul,Nat.cast_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc,Nat.cast_mul,mul_comm (w i:ℚ)]
  exact mul_le_mul_of_nonneg_left (pay i hi) (by positivity)

#print axioms transfer
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
