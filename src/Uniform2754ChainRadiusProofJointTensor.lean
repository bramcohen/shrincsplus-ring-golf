import Uniform2754ChainRadiusProofJointBind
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

def span (cs : List Group) := (cs.map Group.n).sum

inductive Hit : List Group → ℕ → List PoolBlock → Prop where
  | empty : Hit [] 0 []
  | more {cs a L i} (c : Group) (hi : i ≤ c.n) (tail : Hit cs a L) :
      Hit (c::cs) (c.lane*i+a) (remGroup c i::L)

theorem sweepCongr (cs : List Group) (F G : ℕ → List PoolBlock → ℚ)
    (eq : ∀ a L, Hit cs a L → F a L = G a L) : jointSweep cs F = jointSweep cs G := by
  induction cs generalizing F G with
  | nil => exact eq _ _ .empty
  | cons c cs ih =>
    rw [jointSweep,jointSweep]
    refine sum_congr rfl fun i hi => ?_
    rw [ih _ (fun a L => G (c.lane*i+a) (remGroup c i::L))
      (fun a L h => eq _ _ (.more c (Nat.le_of_lt_succ (mem_range.mp hi)) h))]

theorem sweepScale (cs : List Group) (q : ℚ) (F : ℕ → List PoolBlock → ℚ) :
    jointSweep cs (fun a L => q * F a L) = q * jointSweep cs F := by
  induction cs generalizing F with
  | nil => rfl
  | cons c cs ih =>
    rw [jointSweep,jointSweep,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [ih (fun a L => F (c.lane*i+a) (remGroup c i::L))]
    ring

theorem sweepAppend (cs ds : List Group) (F : ℕ → List PoolBlock → ℚ) :
    jointSweep (cs++ds) F =
      jointSweep cs (fun a L => jointSweep ds (fun b M => F (a+b) (L++M))) := by
  induction cs generalizing F with
  | nil => simp [jointSweep]
  | cons c cs ih =>
    rw [List.cons_append,jointSweep,jointSweep]
    refine sum_congr rfl fun i hi => ?_
    rw [ih]
    simp only [Nat.add_assoc,List.cons_append]

theorem assignAppend (cs ds : List Assignment.Block) (F : Assignment.Eval) :
    Assignment.aggregate (cs++ds) F =
      Assignment.aggregate cs (fun a b => Assignment.aggregate ds (fun u v => F (a+u) (b+v))) := by
  induction cs generalizing F with
  | nil => simp [Assignment.aggregate]
  | cons c cs ih =>
    rw [List.cons_append,Assignment.aggregate,Assignment.aggregate,Assignment.category,Assignment.category]
    refine sum_congr rfl fun i hi => ?_
    rw [ih]
    simp only [Nat.add_assoc]

theorem sweepFactors (cs ds : List Group)
    (F G H : ℕ → List PoolBlock → ℚ)
    (eq : ∀ a L, Hit cs a L → ∀ b M, Hit ds b M → F (a+b) (L++M) = G a L * H b M) :
    jointSweep (cs++ds) F = jointSweep cs G * jointSweep ds H := by
  rw [sweepAppend,mul_comm,←sweepScale]
  refine sweepCongr _ _ _ fun a L ha => ?_
  rw [mul_comm,←sweepScale]
  exact sweepCongr _ _ _ fun b M hb => eq a L ha b M hb

#print axioms sweepFactors
end Joint

namespace Joint

theorem laneHit {cs : List Group} {a : ℕ} {L : List PoolBlock} (h : Hit cs a L)
    (lane age : ℕ) (same : ∀ c ∈ cs, c.lane = lane ∧ c.age = age) :
    (∃ m ≤ span cs, a = lane*m ∧ m + width L = span cs) ∧
      (∀ t ∈ L, t.recent = age) := by
  induction h with
  | empty => exact ⟨⟨0,le_rfl,by simp,rfl⟩, by simp⟩
  | @more cs a L i c hi tail ih =>
    obtain ⟨e,r⟩ := same c (by simp)
    obtain ⟨⟨m,b,q,x⟩,u⟩ := ih (fun z hz => same z (by simp [hz]))
    refine ⟨⟨i+m,?_,?_,?_⟩,?_⟩
    · simp only [span,List.map_cons,List.sum_cons];exact Nat.add_le_add hi b
    · rw [e,q,Nat.mul_add]
    · simp only [span,width,List.map_cons,List.sum_cons,remGroup] at *
      omega
    intro t ht
    rcases List.mem_cons.mp ht with rfl|s
    · exact r
    exact u _ s

theorem monoAggregate (cs : List PoolBlock) (age : ℕ)
    (same : ∀ c ∈ cs, c.recent = age)
    (F G : Assignment.Eval)
    (eq : ∀ i ≤ width cs, F i (i*age) = G i (i*age)) :
    Assignment.aggregate (cs.map blocks) F = Assignment.aggregate (cs.map blocks) G := by
  induction cs generalizing F G with
  | nil => simpa [Assignment.aggregate] using eq 0 (Nat.zero_le _)
  | cons c cs ih =>
    simp only [List.map_cons,Assignment.aggregate,Assignment.category,blocks]
    refine sum_congr rfl fun i hi => ?_
    refine congrArg (_ * ·) (congrArg (_ * ·) (ih (fun b hb => same _ (by simp [hb])) _ _ ?_))
    intro j hj
    rw [same c (by simp),←Nat.add_mul]
    apply eq
    simp only [width,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.le_of_lt_succ (mem_range.mp hi)) hj

#print axioms monoAggregate
end Joint

namespace Joint
def setLane (v : ℕ) (c : Group) : Group := {c with lane:=v}

theorem rescale (cs : List Group) (v : ℕ) (F : ℕ → List PoolBlock → ℚ) :
    jointSweep (cs.map (setLane v)) F =
      jointSweep (cs.map (setLane 1)) (fun a L => F (v*a) L) := by
  induction cs generalizing F with
  | nil => simp [jointSweep]
  | cons c cs ih =>
    simp only [List.map_cons,jointSweep,setLane]
    refine sum_congr rfl fun i hi => ?_
    rw [ih]
    simp [remGroup,Nat.mul_add]

def oneTest (m D a : ℕ) (L : List PoolBlock) :=
  Assignment.aggregate (L.map blocks)
    (fun i _ => (2048:ℚ)^i * if a=m ∧ i=D then 1 else 0)

def lanePrice (cs : List Group) (age m D : ℕ) :=
  (_root_.Uniform2754.Small.Packed.limb (2^128)
    (jointPack (29-age) (2^128) (cs.map (setLane 1))) (29*D+m) : ℚ)

theorem laneRead (cs : List Group) (age m D : ℕ)
    (ha : age ≤ 1) (sz : span cs ≤ 28) (hm : m ≤ 28)
    (same : ∀ c ∈ cs,c.age=age)
    (safe : jointPack (29-age) 1 (cs.map (setLane 1)) < 2^128) :
    jointSweep (cs.map (setLane 1)) (oneTest m D) = lanePrice cs age m D := by
  rw [lanePrice,←jointRead _ _ _ _ safe]
  refine sweepCongr _ _ _ fun a L hit => ?_
  have cond : ∀ c ∈ cs.map (setLane 1), c.lane=1 ∧ c.age=age := by
    intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    exact ⟨rfl,same t ht⟩
  obtain ⟨⟨u,hu,e,_⟩,s⟩ := laneHit hit 1 age cond
  have h : a ≤ 28 := by
    have z : span (cs.map (setLane 1)) = span cs := by simp [span,setLane,List.map_map,Function.comp_def]
    omega
  apply monoAggregate _ age s
  intro i hi
  have eq : (29-age)*i+i*age=29*i := by
    have u := Nat.sub_add_cancel (show age ≤ 29 by omega)
    rw [mul_comm i age,←Nat.add_mul,u]
  rw [eq]
  split_ifs <;> first | rfl | omega

#print axioms laneRead
end Joint

namespace Joint

def pairTest (m t D J a : ℕ) (L : List PoolBlock) :=
  Assignment.aggregate (L.map blocks)
    (fun i j => (2048:ℚ)^i * if a=m+29*t ∧ i=D+J ∧ j=J then 1 else 0)

theorem lanePair {L M : List PoolBlock} {a b m : ℕ}
    (cold : ∀ c ∈ L,c.recent=0) (hot : ∀ c ∈ M,c.recent=1) (ha : a ≤ 28) (hm : m ≤ 28)
    (div : 29 ∣ b) (t D J : ℕ) :
    pairTest m t D J (a+b) (L++M) =
      oneTest m D a L * oneTest (29*t) J b M := by
  unfold pairTest oneTest
  rw [List.map_append,assignAppend]
  conv_rhs => rw [mul_comm,←aggregateFactor]
  apply monoAggregate _ 0 cold
  intro i _
  conv_rhs => rw [mul_comm,←aggregateFactor]
  apply monoAggregate _ 1 hot
  intro j _
  obtain ⟨k,rfl⟩ := div
  simp only [Nat.mul_zero,Nat.mul_one,Nat.zero_add,pow_add]
  split_ifs <;> first | omega | ring

theorem pairRead (cs ds : List Group) (m t D J : ℕ)
    (cm : span cs ≤ 28) (dm : span ds ≤ 28) (hm : m ≤ 28) (ht : t ≤ 28)
    (cold : ∀ c ∈ cs,c.age=0) (hot : ∀ c ∈ ds,c.age=1)
    (safeC : jointPack 29 1 (cs.map (setLane 1)) < 2^128)
    (safeH : jointPack 28 1 (ds.map (setLane 1)) < 2^128) :
    jointSweep (cs.map (setLane 1)++ds.map (setLane 29)) (pairTest m t D J) =
      lanePrice cs 0 m D * lanePrice ds 1 t J := by
  rw [←laneRead cs 0 m D (by decide) cm hm cold safeC,←laneRead ds 1 t J (by decide) dm ht hot safeH]
  have eq : jointSweep (ds.map (setLane 29)) (oneTest (29*t) J) =
      jointSweep (ds.map (setLane 1)) (oneTest t J) := by
    rw [rescale ds 29]
    simp only [oneTest,Nat.mul_right_inj (by decide : (29:ℕ) ≠ 0)] <;> rfl
  rw [←eq]
  apply sweepFactors
  intro a L h b M q
  obtain ⟨⟨x,hx,e,_⟩,s⟩ := laneHit h 1 0 (by
    intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    exact ⟨rfl,cold z hz⟩)
  obtain ⟨⟨y,hy,f,_⟩,r⟩ := laneHit q 29 1 (by
    intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    exact ⟨rfl,hot z hz⟩)
  have z : span (cs.map (setLane 1)) = span cs := by simp [span,setLane,List.map_map,Function.comp_def]
  exact lanePair s r (by omega) hm ⟨y,f⟩ t D J

#print axioms pairRead
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
