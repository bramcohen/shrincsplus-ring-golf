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
section
section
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
