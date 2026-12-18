import Uniform2754ChainRadiusProofTenInvoice
import Uniform2754SmallWide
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

structure Atom where
  count : ℕ
  pay : ℕ
  shift : ℕ

def sweep : List Atom → (ℕ → ℚ) → ℚ
  | [],F => F 0
  | a::cs,F => ∑ i ∈ range (a.count+1), (a.count.choose i:ℚ) *
      ((a.pay:ℚ)^i * sweep cs (fun z => F (a.shift*i+z)))

def series : List Atom → ℕ[X]
  | [] => 1
  | a::cs => (Polynomial.C a.pay * Polynomial.X^a.shift + 1)^a.count * series cs

def pack (R : ℕ) (cs : List Atom) :=
  (cs.map fun a => (a.pay * R^a.shift + 1)^a.count).prod

theorem packed (R : ℕ) (cs : List Atom) : (series cs).eval R = pack R cs := by
  induction cs with
  | nil => simp [series,pack]
  | cons a cs ih =>
    rw [series,eval_mul,ih]
    simp [pack,eval_pow]

theorem coeffStep (a : Atom) (cs : List Atom) (k : ℕ) :
    (series (a::cs)).coeff k =
      ∑ i ∈ range (a.count+1),a.count.choose i * (a.pay^i *
        (if a.shift*i ≤ k then (series cs).coeff (k-a.shift*i) else 0)) := by
  rw [series,add_pow,sum_mul,finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  have step : ((Polynomial.C a.pay * Polynomial.X^a.shift : ℕ[X]) ^ i * 1 ^ (a.count-i) *
      (a.count.choose i : ℕ[X])) * series cs =
      Polynomial.C (a.count.choose i) * (Polynomial.C (a.pay^i) * (series cs * Polynomial.X^(a.shift*i))) := by
    rw [mul_pow,←pow_mul,map_pow,show Polynomial.C (a.count.choose i : ℕ) = ((a.count.choose i : ℕ):ℕ[X]) from Polynomial.C_eq_natCast _,one_pow]
    ring
  rw [step,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow']

theorem moments (cs : List Atom) (k : ℕ) :
    sweep cs (fun i => if i=k then 1 else 0) = ((series cs).coeff k : ℚ) := by
  induction cs generalizing k with
  | nil => simp [sweep,series,coeff_one,eq_comm]
  | cons a cs ih =>
    rw [sweep,coeffStep,Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Nat.cast_mul,Nat.cast_pow]
    by_cases z : a.shift*i ≤ k
    · have e : (fun x : ℕ => if a.shift*i+x=k then (1:ℚ) else 0) =
          (fun x => if x=k-a.shift*i then 1 else 0) := by
        funext x
        split_ifs <;> first | rfl | omega
      rw [e,ih,if_pos z]
    have e : (fun x : ℕ => if a.shift*i+x=k then (1:ℚ) else 0) =
          (fun x => if x=0 then 0 else 0) := by
      funext x;rw [if_neg (by omega),ite_self]
    have zero (L : List Atom) : sweep L (fun _ => 0) = 0 := by
      induction L with
      | nil => rfl
      | cons a cs ih => simp [sweep,ih]
    simp only [e,ite_self,zero,if_neg z,Nat.cast_zero]

theorem read (cs : List Atom) (R k : ℕ) (safe : pack 1 cs < R) :
    sweep cs (fun i => if i=k then 1 else 0) =
      (_root_.Uniform2754.Small.Packed.limb R (pack R cs) k : ℚ) := by
  rw [moments,←packed,_root_.Uniform2754.Small.Packed.polynomial_limb _ _ (by rw [packed];exact safe)]

#print axioms read
end Joint

namespace Joint

theorem scalar (cs : List Atom) (a : ℚ) (F : ℕ → ℚ) :
    sweep cs (fun x => a * F x) = a * sweep cs F := by
  induction cs generalizing F with
  | nil => rfl
  | cons b cs ih =>
    rw [sweep,sweep,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ih (fun x => F (b.shift*i+x))]
    ring

structure PoolBlock where
  n : ℕ
  unit : ℕ
  recent : ℕ

def terms (b : ℕ) (c : PoolBlock) : Atom := ⟨c.n,c.unit,b+c.recent⟩

def blocks (c : PoolBlock) : Assignment.Block := ⟨c.n,(c.unit:ℚ)/2048,c.recent⟩

theorem transform (b : ℕ) (cs : List PoolBlock) (F : ℕ → ℚ) :
    Assignment.aggregate (cs.map blocks) (fun i j => (2048:ℚ)^i * F (b*i+j)) =
    sweep (cs.map (terms b)) F := by
  induction cs generalizing F with
  | nil => simp [Assignment.aggregate,sweep]
  | cons c cs ih =>
    simp only [List.map_cons,Assignment.aggregate,Assignment.category,sweep,terms,blocks]
    refine sum_congr rfl fun i _ => ?_
    have g (a : ℚ) (ds : List Assignment.Block) (V : Assignment.Eval) :
        Assignment.aggregate ds (fun x y => a * V x y) = a * Assignment.aggregate ds V := by
      induction ds generalizing V with
      | nil => rfl
      | cons d ds hh =>
        rw [Assignment.aggregate,Assignment.aggregate,Assignment.category,Assignment.category,mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [hh (fun x y => V (i+x) (i*d.recent+y))]
        ring
    let W := fun x => F ((b+c.recent)*i+x)
    have eq : (fun x y : ℕ => (2048:ℚ)^(i+x) * F (b*(i+x)+(i*c.recent+y))) =
        (fun x y => 2048^i * (2048^x * W (b*x+y))) := by
      funext x y
      rw [pow_add,mul_assoc,show b*(i+x)+(i*c.recent+y) = (b+c.recent)*i+(b*x+y) by ring]
    rw [eq,g _ _ (fun x y => (2048:ℚ)^x * W (b*x+y)),ih W,div_pow]
    unfold W
    field_simp

theorem aggregateRead (b : ℕ) (cs : List PoolBlock) (R k : ℕ)
    (safe : pack 1 (cs.map (terms b)) < R) :
    Assignment.aggregate (cs.map blocks)
      (fun i j => (2048:ℚ)^i * if b*i+j=k then 1 else 0) =
      (_root_.Uniform2754.Small.Packed.limb R (pack R (cs.map (terms b))) k : ℚ) := by
  rw [transform b cs (fun x => if x=k then 1 else 0),read _ _ _ safe]

#print axioms aggregateRead
end Joint

namespace Joint

def width (cs : List PoolBlock) := (cs.map PoolBlock.n).sum

theorem boundAggregate (cs : List PoolBlock)
    (ok : ∀ c ∈ cs,c.recent ≤ 1) (F G : Assignment.Eval)
    (eq : ∀ i ≤ width cs, ∀ j ≤ i, F i j = G i j) :
    Assignment.aggregate (cs.map blocks) F = Assignment.aggregate (cs.map blocks) G := by
  induction cs generalizing F G with
  | nil => exact eq 0 (Nat.zero_le _) 0 le_rfl
  | cons c cs ih =>
    simp only [List.map_cons,Assignment.aggregate,Assignment.category,blocks]
    refine sum_congr rfl fun i hi => ?_
    have l := mem_range.mp hi
    have z : i*c.recent ≤ i := by simpa using Nat.mul_le_mul_left i (ok c (by simp))
    refine congrArg (_ * ·) (congrArg (_ * ·) (ih (fun b hb => ok _ (by simp [hb])) _ _ ?_))
    intro j hj k hk
    apply eq
    · simp only [width,List.map_cons,List.sum_cons] at *
      omega
    omega

theorem aggregateFactor (ds : List Assignment.Block) (a : ℚ) (V : Assignment.Eval) :
    Assignment.aggregate ds (fun x y => a * V x y) = a * Assignment.aggregate ds V := by
  induction ds generalizing V with
  | nil => rfl
  | cons d ds hh =>
    rw [Assignment.aggregate,Assignment.aggregate,Assignment.category,Assignment.category,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hh (fun x y => V (i+x) (i*d.recent+y))]
    ring

theorem point (b : ℕ) (cs : List PoolBlock)
    (ok : ∀ c ∈ cs,c.recent ≤ 1) (sz : width cs < b) (R i j : ℕ) (lt : j < b)
    (safe : pack 1 (cs.map (terms b)) < R) :
    Assignment.aggregate (cs.map blocks) (fun x y => if x=i ∧ y=j then 1 else 0) =
      (_root_.Uniform2754.Small.Packed.limb R (pack R (cs.map (terms b))) (b*i+j) : ℚ) / 2048^i := by
  rw [eq_div_iff (by positivity : (2048:ℚ)^i ≠ 0),←aggregateRead b cs R _ safe,mul_comm,←aggregateFactor]
  apply boundAggregate cs ok
  intro x hx y hy
  have h : b*x+y=b*i+j ↔ x=i ∧ y=j := by
    constructor
    · intro e
      have f : x=i := by
        rcases lt_trichotomy x i with a|a|a
        · have t := Nat.mul_le_mul_left b (show x+1 ≤ i by omega)
          rw [Nat.mul_add,Nat.mul_one] at t
          omega
        · exact a
        have t := Nat.mul_le_mul_left b (show i+1 ≤ x by omega)
        rw [Nat.mul_add,Nat.mul_one] at t
        omega
      subst x;omega
    rintro ⟨rfl,rfl⟩;rfl
  simp only [h]
  split
  · rename_i t
    rw [t.1]
  simp

theorem dot (b : ℕ) (cs : List PoolBlock)
    (ok : ∀ c ∈ cs,c.recent ≤ 1) (sz : width cs < b) (R i : ℕ)
    (safe : pack 1 (cs.map (terms b)) < R) (F : ℕ → ℚ) :
    Assignment.aggregate (cs.map blocks) (fun x y => if x=i then F y else 0) =
      ∑ j ∈ range b,F j * ((_root_.Uniform2754.Small.Packed.limb R
        (pack R (cs.map (terms b))) (b*i+j) : ℚ) / 2048^i) := by
  let W := fun j x y : ℕ => F j * (if x=i ∧ y=j then 1 else 0)
  have p (j : ℕ) (h : j ∈ range b) :
      F j * ((_root_.Uniform2754.Small.Packed.limb R
        (pack R (cs.map (terms b))) (b*i+j) : ℚ) / 2048^i) =
      Assignment.aggregate (cs.map blocks) (W j) := by
    rw [←point b cs ok sz R i j (mem_range.mp h) safe,←aggregateFactor]
  rw [sum_congr rfl p,ChainRim.aggregateSum]
  apply boundAggregate cs ok
  intro x hx y hy
  have h : y ∈ range b := mem_range.mpr (by omega)
  by_cases e : x=i <;> simp [W,e,mul_ite,h]

#print axioms dot
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
