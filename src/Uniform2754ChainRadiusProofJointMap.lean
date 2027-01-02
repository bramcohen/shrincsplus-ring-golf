import Uniform2754ChainRadiusProofJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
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
end

def stock (freq : Code → ℕ) (cs : List Code) : Data8 :=
  (cs.map fun c => freq c • feature c).sum

def position (p y h : ℕ) (a : Data8) :=
  p*a .count + y*a .young + h*a .age

def groupOf (p y h : ℕ) (freq : Code → ℕ) (c : Code) : Group :=
  ⟨freq c,c.1,c.2.2.1,c.2.2.2,position p y h (feature c)⟩

def poolCounts (cs : List PoolBlock) (k : ℚ × ℕ) :=
  (cs.map fun t => if ((t.unit:ℚ)/2048,t.recent)=k then t.n else 0).sum

def Compatible (freq : Code → ℕ) (cs : List Code) (x : Summary8) (L : List PoolBlock) :=
  Reached freq cs x ∧
    (∀ k, poolCounts L k + x.2 (.kind k) = stock freq cs (.kind k)) ∧
    (∀ c ∈ L,c.unit ∈ [1,2,4,8] ∧ c.recent ≤ 1)

theorem addCompatible (p y h : ℕ) (freq : Code → ℕ) (c : Code) (cs : List Code)
    {i : ℕ} (bound : i ∈ range (freq c+1)) (hc : c ∈ ten)
    (x : Summary8) (L : List PoolBlock) (ok : Compatible freq cs x L) :
    Compatible freq (c::cs) (i • (feature c,feature c)+x)
      (remGroup (groupOf p y h freq c) i::L) := by
  refine ⟨.add bound ok.1,?_,?_⟩
  · intro k
    have a := ok.2.1 k
    have b := mem_range.mp bound
    simp only [poolCounts,List.map_cons,List.sum_cons,stock,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Prod.snd_add,Prod.smul_snd,remGroup,groupOf,feature] at a ⊢
    split <;> simp_all only [mul_zero,mul_one] <;> omega
  intro b hb
  rcases List.mem_cons.mp hb with rfl|e
  · have H : ∀ c ∈ ten,c.2.2.1 ∈ [1,2,4,8] ∧ c.2.2.2 ≤ 1 := by decide +kernel
    exact H _ hc
  exact ok.2.2 b e

theorem mapCodes (p y h : ℕ) (freq : Code → ℕ) (cs : List Code)
    (sub : ∀ c ∈ cs,c ∈ ten)
    (F : Summary8 → ℚ) (G : ℕ → List PoolBlock → ℚ)
    (agree : ∀ x L, Compatible freq cs x L → F x = G (position p y h x.1) L) :
    binSum (cs.map fun c => (freq c,unpack c)) F =
      jointSweep (cs.map (groupOf p y h freq)) G := by
  induction cs generalizing F G with
  | nil =>
    have e := agree 0 [] ⟨.zero,by simp [poolCounts,stock],by simp⟩
    simpa [binSum,jointSweep,position] using e
  | cons c cs ih =>
    simp only [List.map_cons,binSum,unpack,jointSweep]
    refine sum_congr rfl fun i hi => ?_
    apply congrArg (((freq c).choose i:ℚ) * ·)
    apply congrArg ((c.1:ℚ)^i * ·)
    apply ih (fun j hj => sub j (List.mem_cons_of_mem _ hj))
    intro x L ok
    have eq : position p y h (i • (feature c,feature c)+x : Summary8).1 =
        (groupOf p y h freq c).lane*i + position p y h x.1 := by
      simp [position,groupOf]
      ring
    exact (agree _ _ (addCompatible p y h freq c cs hi (sub c (by simp)) x L ok)).trans
      (by rw [eq])

#print axioms mapCodes
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
