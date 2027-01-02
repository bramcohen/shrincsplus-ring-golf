import Uniform2754ChainRimCross
import Uniform2754ChainRadiusProofJointSize
import Uniform2754ChainRadiusProofJointMixMini
import Uniform2754ChainRadiusProofJointPair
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
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

set_option maxHeartbeats 800000
def keyHot : ℚ × ℕ := (8/2048,1)

def fullHot (cs : List Group) :=
  (cs.map fun c => if ((c.unit:ℚ)/2048,c.age) = keyHot then c.n else 0).sum

def keep (c : Group) : Group :=
  if ((c.unit:ℚ)/2048,c.age) = keyHot then {c with enter:=0} else c

theorem hotCap {cs : List Group} {a : ℕ} {L : List PoolBlock} (h : Hit cs a L) :
    poolCounts L keyHot ≤ fullHot cs := by
  induction h with
  | empty => exact le_rfl
  | @more cs a L i c hi tail ih =>
    simp only [poolCounts,remGroup,fullHot,List.map_cons,List.sum_cons] at *
    split <;> omega

theorem suppressed (cs : List Group) (F : ℕ → List PoolBlock → ℚ) :
    jointSweep (cs.map keep) F =
      jointSweep cs (fun a L => if poolCounts L keyHot = fullHot cs then F a L else 0) := by
  induction cs generalizing F with
  | nil => simp [jointSweep,fullHot,poolCounts]
  | cons c cs ih =>
    by_cases h : ((c.unit:ℚ)/2048,c.age)=keyHot
    · rw [List.map_cons,keep,if_pos h,jointSweep,jointSweep]
      refine sum_congr rfl fun i hi => ?_
      rw [ih]
      by_cases z : i=0
      · subst i
        simp [poolCounts,fullHot,remGroup,h]
      have zero : jointSweep cs (fun _ _ => 0) = 0 := by
        simpa using sweepScale cs 0 (fun _ _ => 1)
      have e (a : ℕ) (L : List PoolBlock) (ok : Hit cs a L) :
          poolCounts (remGroup c i::L) keyHot ≠ fullHot (c::cs) := by
        have b := hotCap ok
        have t := mem_range.mp hi
        simp only [poolCounts,fullHot,remGroup,List.map_cons,List.sum_cons,h,if_true] at *
        omega
      have q := sweepCongr cs
        (fun a L => if poolCounts (remGroup c i::L) keyHot = fullHot (c::cs)
          then F (c.lane*i+a) (remGroup c i::L) else 0)
        (fun _ _ => 0) (fun a L t => if_neg (e a L t))
      rw [q,zero]
      simp [zero_pow z]
    rw [List.map_cons,keep,if_neg h,jointSweep,jointSweep]
    refine sum_congr rfl fun i hi => ?_
    rw [ih]
    simp only [poolCounts,fullHot,remGroup,List.map_cons,List.sum_cons,h,if_false,zero_add] <;> rfl

#print axioms suppressed
end Joint

end LatePair
end Duty
end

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

theorem isHot (a b : ℕ) : ((a:ℚ)/2048,b) = keyHot ↔ a=8 ∧ b=1 := by
  simp only [keyHot,Prod.mk.injEq,div_left_inj' (by norm_num : (2048:ℚ) ≠ 0)]
  norm_cast

theorem hotIdentity {freq : Code → ℕ} {cs : List Code} {x : Summary8}
    (h : Reached freq cs x) (sub : ∀ c ∈ cs,c ∈ ten) :
    x.1 .young + x.2 (.kind keyHot) = x.1 .age := by
  induction h with
  | zero => rfl
  | @add cs c x i hi tail ih =>
    have b := ih (fun j hj => sub j (by simp [hj]))
    have all : ∀ c ∈ ten,feature c .young + feature c (.kind keyHot) =
        feature c .age := by
      intro t ht
      simp only [ten,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [feature,isHot] <;> decide
    have a := congrArg (i * ·) (all c (sub c (by simp)))
    rw [Nat.mul_add] at a
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    omega

theorem fullEq (freq : Code → ℕ) :
    fullHot (ten.map (groupOf 1 0 28 freq)) = stock freq ten (.kind keyHot) := by
  simp only [stock,fullHot,ten,feature,groupOf,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Pi.zero_apply]
  
def quietCell (freq : Code → ℕ) (m t D J : ℕ) :=
  binSum (catalogue freq) (fun x => if x.1 .young=x.1 .age then
    Assignment.aggregate (residual freq x)
      (pointTest m t D J (position 1 0 28 x.1)) else 0)

theorem quietJoint (freq : Code → ℕ) (m t D J : ℕ) :
    quietCell freq m t D J =
      jointSweep ((ten.map (groupOf 1 0 28 freq)).map keep)
        (pairTest m t D J) := by
  rw [suppressed,fullEq,quietCell]
  refine mapCodes 1 0 28 freq ten (fun _ t => t) _ _ ?_
  intro x L ok
  have eq : poolCounts L keyHot = stock freq ten (.kind keyHot) ↔ x.1 .young=x.1 .age := by
    have a := hotIdentity ok.1 (fun _ t => t)
    have b := ok.2.1 keyHot
    omega
  simp only [eq,restoreResidual ok,pointRestore _ _ _ _ _ L ok.2.2]

#print axioms quietJoint
end Joint

namespace Joint

def quietGroups (freq : Code → ℕ) : List Group :=
  [⟨freq (2,1,2,1),2,2,1,29⟩,⟨freq (4,1,4,1),4,4,1,29⟩,⟨freq (8,0,8,1),0,8,1,29⟩]

theorem quietCoefficient (freq : Code → ℕ) (m t D J : ℕ)
    (cn : span (coldGroups freq) ≤ 28) (hn : span (hotGroups freq) ≤ 28)
    (hm : m ≤ 28) (ht : t ≤ 28)
    (safeC : jointPack 29 1 ((coldGroups freq).map (setLane 1)) < 2^128)
    (safeH : jointPack 28 1 ((quietGroups freq).map (setLane 1)) < 2^128) :
    quietCell freq m t D J =
      lanePrice (coldGroups freq) 0 m D * lanePrice (quietGroups freq) 1 t J := by
  have eq : (ten.map (groupOf 1 0 28 freq)).map keep =
      (coldGroups freq).map (setLane 1) ++ (quietGroups freq).map (setLane 29) := by
    simp only [coldGroups,coldCodes,groupOf,quietGroups,ten,setLane,keep,position,feature,
      List.map_cons,List.map_nil,isHot] <;> norm_num
  rw [quietJoint,eq]
  apply pairRead (coldGroups freq) (quietGroups freq) _ _ _ _ cn hn hm ht _ _ safeC safeH
  · intro c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    exact (show ∀ k ∈ coldCodes,k.2.2.2=0 by decide) k hk
  simp [quietGroups]

#print axioms quietCoefficient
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

theorem affine (freq : Code → ℕ) (cs : List Code)
    (F G H : Summary8 → ℚ) (a b : ℚ)
    (eq : ∀ x, Reached freq cs x → F x = a * G x + b * H x) :
    binSum (cs.map fun c => (freq c,unpack c)) F =
      a * binSum (cs.map fun c => (freq c,unpack c)) G +
      b * binSum (cs.map fun c => (freq c,unpack c)) H := by
  induction cs generalizing F G H with
  | nil => exact eq 0 .zero
  | cons c cs ih =>
    simp only [List.map_cons,binSum,unpack,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [unpack] at ih
    rw [ih _ (fun x => G (i • (feature c,feature c)+x)) (fun x => H (i • (feature c,feature c)+x))
      (fun x hx => eq _ (.add hi hx))]
    ring

theorem compatibleOf {freq : Code → ℕ} {cs : List Code} {x : Summary8}
    (h : Reached freq cs x) (sub : ∀ c ∈ cs,c ∈ ten) :
    ∃ L, Compatible freq cs x L := by
  induction h with
  | zero => exact ⟨[],.zero,by simp [poolCounts,stock],by simp⟩
  | @add cs c x i hi tail ih =>
    obtain ⟨L,hL⟩ := ih (fun j hj => sub j (by simp [hj]))
    exact ⟨_,addCompatible 1 0 28 freq c cs hi (sub c (by simp)) x L hL⟩

theorem room {freq : Code → ℕ} {cs : List Code} {x : Summary8}
    (h : Reached freq cs x) (sub : ∀ c ∈ cs,c ∈ ten) :
    x.1 .age ≤ x.1 .count ∧ x.1 .count ≤ stock freq cs .count := by
  induction h with
  | zero => simp [stock]
  | @add cs c x i hi tail ih =>
    obtain ⟨ha,hc⟩ := ih (fun j hj => sub j (by simp [hj]))
    have b := mem_range.mp hi
    have l := (show ∀ c ∈ ten,c.2.2.2 ≤ 1 by decide) _ (sub c (by simp))
    have z : i*c.2.2.2 ≤ i := by simpa using Nat.mul_le_mul_left i l
    simp only [stock,List.map_cons,List.sum_cons,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Prod.fst_add,Prod.smul_fst,feature,mul_one] at hc ⊢
    omega

theorem stockCount (freq : Code → ℕ) :
    stock freq ten .count = mass freq (fun _ => 1) := by
  simp [stock,feature,mass,ten]

theorem hotCount (freq : Code → ℕ) :
    stock freq ten (.kind keyHot) = freq (8,0,8,1) := by
  simp only [stock,feature,ten,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Pi.add_apply,Pi.smul_apply,smul_eq_mul,isHot,Pi.zero_apply]; norm_num

def weighted (freq : Code → ℕ) (m t D J : ℕ) (R : ℕ → ℚ) :=
  binSum (catalogue freq) (fun x =>
    if x.1 .count=m+t ∧ x.1 .age=t then
      R (x.1 .young) * Assignment.aggregate (residual freq x)
        (fun i j => if i=D+J ∧ j=J then 1 else 0)
    else 0)

theorem splitCost (freq : Code → ℕ) (m t D J : ℕ) (R : ℕ → ℚ)
    (n : mass freq (fun _ => 1) ≤ 28) (h : freq (8,0,8,1) ≤ 1) (hm : m ≤ 28) :
    weighted freq m t D J R =
      (R (t-1) * pairCell freq m t D J +
        (R t - R (t-1)) * quietCell freq m t D J) / 2048^(D+J) := by
  rw [add_div,←div_mul_eq_mul_div,←div_mul_eq_mul_div]
  unfold weighted pairCell quietCell catalogue
  apply affine
  intro x hx
  have ht := hotIdentity hx (fun _ t => t)
  obtain ⟨L,ok⟩ := compatibleOf hx (fun _ t => t)
  have hk := ok.2.1 keyHot
  rw [hotCount] at hk
  obtain ⟨a,b⟩ := room hx (fun _ t => t)
  rw [stockCount] at b
  have key : position 1 0 28 x.1 = m+29*t ↔ x.1 .count=m+t ∧ x.1 .age=t := by
    unfold position;omega
  simp only [pointExpand,key]
  by_cases e : x.1 .count=m+t ∧ x.1 .age=t
  · rw [if_pos e,if_pos e]
    by_cases y : x.1 .young=x.1 .age
    · rw [if_pos y,y,e.2];field_simp;ring
    rw [if_neg y,show x.1 .young=t-1 by omega]
    field_simp
    <;> ring
  simp [e]

#print axioms splitCost
end Joint

namespace Joint

def jointValue (freq : Code → ℕ) (m t D J : ℕ) (R : ℕ → ℚ) :=
  let A := lanePrice (coldGroups freq) 0 m D
  let B := lanePrice (hotGroups freq) 1 t J
  let C := lanePrice (quietGroups freq) 1 t J
  A * (R (t-1) * (B-C) + R t * C) / 2048^(D+J)

theorem exactValue (freq : Code → ℕ) (m t D J : ℕ) (R : ℕ → ℚ)
    (n : mass freq (fun _ => 1) ≤ 28) (h : freq (8,0,8,1) ≤ 1) (hm : m ≤ 28) (ht : t ≤ 28) :
    weighted freq m t D J R = jointValue freq m t D J R := by
  obtain ⟨cn,hn⟩ := spanBound freq n
  have sQ : jointPack 28 1 ((quietGroups freq).map (setLane 1)) < 2^128 := by
    apply safeLane _ _ (show span (quietGroups freq) ≤ 28 from hn)
    simp [quietGroups]
  rw [splitCost freq m t D J R n h hm,pairCoefficient _ _ _ _ _ cn hn hm ht
    (coldSize freq n) (hotSize freq n),quietCoefficient _ _ _ _ _ cn hn hm ht (coldSize freq n) sQ]
  unfold jointValue
  dsimp only
  ring

theorem actualValue {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (hn : n ≤ 28)
    (m t D J : ℕ) (R : ℕ → ℚ) (hm : m ≤ 28) (ht : t ≤ 28) :
    weighted freq m t D J R = jointValue freq m t D J R :=
  exactValue _ _ _ _ _ _ (by have := P.count;omega)
    (P.marks (8,0,8,1) (by decide) (by decide) (by decide) (by decide)).1 hm ht

#print axioms actualValue
end Joint

namespace Joint

def mixedFreq : Code → ℕ
  | (1,0,1,0) => 9
  | (1,0,2,0) => 3
  | (2,0,2,0) => 8
  | (2,1,2,1) => 2
  | c => if c ∈ ten then 1 else 0

theorem mixedPrice (R : ℕ → ℚ) :
    weighted mixedFreq 4 1 7 2 R =
      (875618556204:ℚ) * (R 0 * 160 + R 1 * 368) / 2048^9 := by
  have n : mass mixedFreq (fun _ => 1) ≤ 28 := by
    rw [(sizes mixedFreq).1,(sizes mixedFreq).2.1,(sizes mixedFreq).2.2.1,(sizes mixedFreq).2.2.2]
    decide +kernel
  have e1 : lanePrice (coldGroups mixedFreq) 0 4 7 = 875618556204 := by
    exact (congrArg (fun t : ℕ => (t:ℚ)) _root_.RadiusMini.mixed28.1).trans (by norm_num)
  have e2 : lanePrice (hotGroups mixedFreq) 1 1 2 = 528 := by
    exact (congrArg (fun t : ℕ => (t:ℚ)) _root_.RadiusMini.mixed28.2.1).trans (by norm_num)
  have e3 : lanePrice (quietGroups mixedFreq) 1 1 2 = 368 := by
    exact (congrArg (fun t : ℕ => (t:ℚ)) _root_.RadiusMini.mixed28.2.2).trans (by norm_num)
  rw [exactValue _ _ _ _ _ _ n (by decide +kernel) (by decide) (by decide),jointValue]
  rw [e1,e2,e3]
  norm_num

#print axioms mixedPrice
end Joint

namespace Joint

theorem binSumScale {U : Type} (I : Finset U) (t : U → ℚ)
    (L : List (Duty.Band Summary8)) (F : U → Summary8 → ℚ) :
    binSum L (fun x => ∑ a ∈ I,t a * F a x) =
      ∑ a ∈ I,t a * binSum L (F a) := by
  induction L generalizing F with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨n,v,z⟩
    rw [binSum]
    simp only [binSum,mul_sum]
    rw [sum_comm (s:=I)]
    refine sum_congr rfl fun i hi => ?_
    rw [ih (fun a x => F a (i • z + x)),mul_sum,mul_sum]
    exact sum_congr rfl fun a _ => by ring

theorem rowExpand (freq : Code → ℕ) (x : Summary8) (d : ℕ) (F : ℕ → ℚ) :
    Assignment.aggregate (residual freq x) (fun i j => if i=d then F j else 0) =
      ∑ j ∈ range (d+1),F j * Assignment.aggregate (residual freq x)
        (fun a b => if a=d ∧ b=j then 1 else 0) := by
  let V := fun j a b : ℕ => F j * (if a=d ∧ b=j then 1 else 0)
  have e (j : ℕ) : F j * Assignment.aggregate (residual freq x)
        (fun a b => if a=d ∧ b=j then 1 else 0) =
      Assignment.aggregate (residual freq x) (V j) := by rw [←aggregateFactor]
  simp only [e]
  rw [ChainRim.aggregateSum]
  let L := kindsList.map fun k => PoolBlock.mk
    (kinds freq (ticket k) - x.2 (.kind (ticket k))) k.1 k.2
  have eq : residual freq x = L.map blocks := rfl
  rw [eq]
  refine boundAggregate L ?_ _ _ ?_
  · intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    exact (show ∀ k ∈ kindsList,k.2 ≤ 1 by decide) z hz
  intro a _ b h
  by_cases ha : a=d
  · have m : b ∈ range (d+1) := mem_range.mpr (by omega)
    simp [V,ha,mul_ite,m]
  simp [V,ha]

def rowMix (freq : Code → ℕ) (m t D : ℕ) (R F : ℕ → ℚ) :=
  binSum (catalogue freq) (fun x =>
    if x.1 .count=m+t ∧ x.1 .age=t then R (x.1 .young) *
      Assignment.aggregate (residual freq x) (fun i j => if i=D then F j else 0)
    else 0)

theorem rowMoment (freq : Code → ℕ) (m t D : ℕ) (R F : ℕ → ℚ) :
    rowMix freq m t D R F =
      ∑ j ∈ range (D+1), F j * weighted freq m t (D-j) j R := by
  unfold rowMix weighted
  rw [←binSumScale _ F _ (fun j x => if x.1 .count=m+t ∧ x.1 .age=t then
    R (x.1 .young) * Assignment.aggregate (residual freq x)
      (fun a b => if a=D-j+j ∧ b=j then 1 else 0) else 0)]
  apply congrArg (binSum (catalogue freq))
  funext x
  by_cases h : x.1 .count=m+t ∧ x.1 .age=t
  · simp only [if_pos h,rowExpand _ _ _ F,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))]
    ring
  simp [h]

#print axioms rowMoment
end Joint

namespace Joint

theorem out (L : List (Duty.Band Summary8)) (a : ℚ) (F G : Summary8 → ℚ)
    (eq : ∀ x,F x = a * G x) :
    binSum L F = a * binSum L G := by
  induction L generalizing F G with
  | nil => exact eq 0
  | cons c cs ih =>
    rcases c with ⟨n,v,z⟩
    simp only [binSum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [ih _ (fun x => G (i • z + x)) (fun x => eq _)]
    ring

def blended (freq : Code → ℕ) (m t : ℕ) (W : ℕ → ℚ)
    (s R q H c D j : ℕ) :=
  binSum (catalogue freq) (fun x =>
    if x.1 .count=m+t ∧ x.1 .age=t then W (x.1 .young) *
      kernelCost s R q H c (residual freq x) D j
    else 0)

theorem ticketBlend {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (hn : n ≤ 28)
    (m t : ℕ) (W : ℕ → ℚ) (hm : m ≤ 28) (ht : t ≤ 28)
    (s R q H c D j : ℕ) :
    blended freq m t W s R q H c D j =
      ((D.factorial * R.descFactorial s : ℕ):ℚ) *
      ∑ k ∈ range (D+1), Signed.mix (sleepers (q-(D+s)) (H-k-s)) (ChainRim.price c) j *
        jointValue freq m t (D-k) k W := by
  let F := fun k => Signed.mix (sleepers (q-(D+s)) (H-k-s)) (ChainRim.price c) j
  have X : (∑ k ∈ range (D+1),F k * jointValue freq m t (D-k) k W) =
      rowMix freq m t D W F := by
    rw [rowMoment]
    exact sum_congr rfl fun k _ => congrArg (F k * ·) (actualValue P hn m t _ _ W hm ht).symm
  rw [X]
  apply out
  intro x
  by_cases h : x.1 .count=m+t ∧ x.1 .age=t
  · simp only [if_pos h,kernelCost,F]
    ring
  simp [h]

#print axioms ticketBlend
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
