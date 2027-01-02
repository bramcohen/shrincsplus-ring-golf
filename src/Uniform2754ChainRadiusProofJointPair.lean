import Uniform2754ChainRadiusProofJointMap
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

def kindsList : List (ℕ × ℕ) := [(1,0),(1,1),(2,0),(2,1),(4,0),(4,1),(8,0),(8,1)]

def ticket (k : ℕ × ℕ) : ℚ × ℕ := ((k.1:ℚ)/2048,k.2)

def factor (b : ℕ) (k : ℕ × ℕ) : ℕ[X] :=
  Polynomial.C k.1 * Polynomial.X^(b+k.2) + 1

def restore (L : List PoolBlock) : List PoolBlock :=
  kindsList.map fun k => ⟨poolCounts L (ticket k),k.1,k.2⟩

theorem groupPower (b : ℕ) (L : List PoolBlock) :
    series ((restore L).map (terms b)) =
      ∏ k ∈ kindsList.toFinset,(factor b k)^(poolCounts L (ticket k)) := by
  have z (K : List (ℕ × ℕ)) (nd : K.Nodup) :
      series ((K.map fun k => PoolBlock.mk (poolCounts L (ticket k)) k.1 k.2).map (terms b)) =
        ∏ k ∈ K.toFinset, (factor b k)^(poolCounts L (ticket k)) := by
    induction K with
    | nil => simp [series]
    | cons k K ih =>
      obtain ⟨off,ok⟩ := List.nodup_cons.mp nd
      rw [List.toFinset_cons,prod_insert (by simpa using off),List.map_cons,List.map_cons,series,ih ok]
      rfl
  exact z _ (by decide)

theorem seriesRestore (b : ℕ) (L : List PoolBlock)
    (ok : ∀ c ∈ L,c.unit ∈ [1,2,4,8] ∧ c.recent ≤ 1) :
    series ((restore L).map (terms b)) = series (L.map (terms b)) := by
  rw [groupPower]
  induction L with
  | nil => simp [poolCounts,series]
  | cons c L ih =>
    have hv := ok c (by simp)
    have mem : (c.unit,c.recent) ∈ kindsList.toFinset := by
      simp [kindsList]
      simp at hv
      omega
    have eq (k : ℕ × ℕ) :
        poolCounts (c::L) (ticket k) =
          (if (c.unit,c.recent)=k then c.n else 0) + poolCounts L (ticket k) := by
      simp [poolCounts,ticket,Prod.ext_iff,div_left_inj' (by norm_num : (2048:ℚ) ≠ 0)]
    simp only [eq,pow_add,prod_mul_distrib]
    rw [ih (fun j hj => ok _ (by simp [hj])),List.map_cons,series]
    rw [prod_eq_single_of_mem (c.unit,c.recent) mem (fun k _ hk =>
      by rw [if_neg (Ne.symm hk),pow_zero]),if_pos rfl]
    rfl
#print axioms seriesRestore
end Joint

namespace Joint
open Polynomial

def residual (freq : Code → ℕ) (x : Summary8) :=
  keys.map fun k => Assignment.Block.mk (kinds freq k - x.2 (.kind k)) k.1 k.2

theorem stockKinds (freq : Code → ℕ) (k : ℚ × ℕ) :
    stock freq ten (.kind k) = kinds freq k := by
  let V := fun c : Code => if ((c.2.2.1:ℚ)/2048,c.2.2.2)=k then 1 else (0:ℕ)
  have z (K : List Code) (nd : K.Nodup) :
      stock freq K (.kind k) = ∑ c ∈ K.toFinset, freq c * V c := by
    induction K with
    | nil => simp [stock]
    | cons c K ih =>
      obtain ⟨off,ok⟩ := List.nodup_cons.mp nd
      rw [List.toFinset_cons,sum_insert (by simpa using off),←ih ok]
      simp [stock,feature,V]
  exact z _ (by decide)

theorem restoreResidual {freq : Code → ℕ} {x : Summary8} {L : List PoolBlock}
    (ok : Compatible freq ten x L) : residual freq x = (restore L).map blocks := by
  have eq (k : ℚ × ℕ) : kinds freq k - x.2 (.kind k) = poolCounts L k := by
    rw [←stockKinds,←ok.2.1 k,Nat.add_sub_cancel]
  unfold residual
  simp only [eq]
  rfl

def moment (a k b : ℕ) (L : List Assignment.Block) :=
  Assignment.aggregate L (fun i j => (2048:ℚ)^i * if b*i+j+a=k then 1 else 0)

theorem missingMoment (a k b : ℕ) (L : List PoolBlock) :
    moment a k b (L.map blocks) = ((series (L.map (terms b)) * Polynomial.X^a).coeff k : ℚ) := by
  unfold moment
  rw [transform b L (fun x => if x+a=k then 1 else 0),coeff_mul_X_pow']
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

theorem combinedRead (freq : Code → ℕ) (p y h b R k : ℕ)
    (safe : jointPack b 1 (ten.map (groupOf p y h freq)) < R) :
    binSum (catalogue freq) (fun x => moment (position p y h x.1) k b (residual freq x)) =
      (_root_.Uniform2754.Small.Packed.limb R (jointPack b R (ten.map (groupOf p y h freq))) k : ℚ) := by
  rw [←jointRead b R _ k safe]
  refine mapCodes p y h freq ten (fun _ t => t) _ _ ?_
  intro x L ok
  rw [restoreResidual ok,missingMoment,seriesRestore b L ok.2.2]
  exact (missingMoment _ _ b L).symm

#print axioms combinedRead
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

def pointTest (m t D J a : ℕ) : Assignment.Eval :=
  fun i j => (2048:ℚ)^i * if a=m+29*t ∧ i=D+J ∧ j=J then 1 else 0

theorem pointExpand (m t D J a : ℕ) (L : List Assignment.Block) :
    Assignment.aggregate L (pointTest m t D J a) =
    (if a=m+29*t then (2048:ℚ)^(D+J) else 0) *
      Assignment.aggregate L (fun i j => if i=D+J ∧ j=J then 1 else 0) := by
  rw [←aggregateFactor]
  apply congrArg (Assignment.aggregate L)
  funext i j
  unfold pointTest
  by_cases h : i=D+J
  · subst i
    split_ifs <;> simp_all
  simp [h]

theorem pointRestore (m t D J a : ℕ) (L : List PoolBlock)
    (ok : ∀ c ∈ L,c.unit ∈ [1,2,4,8] ∧ c.recent ≤ 1) :
    Assignment.aggregate ((restore L).map blocks) (pointTest m t D J a) =
      pairTest m t D J a L := by
  let b := width L + width (restore L) + J + 1
  let R := pack 1 (L.map (terms b)) + 1
  have hz : ∀ c ∈ restore L,c.recent ≤ 1 := by
    intro c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    exact (show ∀ k ∈ kindsList,k.2 ≤ 1 by decide) k hk
  have e (r : ℕ) : pack r ((restore L).map (terms b)) = pack r (L.map (terms b)) := by
    rw [←packed,←packed,seriesRestore _ L ok]
  change _ = Assignment.aggregate (L.map blocks) (pointTest m t D J a)
  have s : pack 1 (L.map (terms b)) < R := Nat.lt_succ_self _
  rw [pointExpand,pointExpand,point b _ hz (by unfold b;omega) R _ _ (by unfold b;omega)
    (by rw [e];exact s),point b L (fun c hc => (ok c hc).2) (by unfold b;omega) R _ _
    (by unfold b;omega) s,e]

def coldCodes : List Code :=
  [(1,0,1,0),(1,0,2,0),(1,0,4,0),(1,0,8,0),(2,0,2,0),(4,0,4,0),(8,0,8,0)]
def hotCodes : List Code := [(2,1,2,1),(4,1,4,1),(8,0,8,1)]
def coldGroups (freq : Code → ℕ) := coldCodes.map (groupOf 1 0 28 freq)
def hotGroups (freq : Code → ℕ) := hotCodes.map (groupOf 1 0 28 freq)

def pairCell (freq : Code → ℕ) (m t D J : ℕ) :=
  binSum (catalogue freq) (fun x => Assignment.aggregate (residual freq x)
    (pointTest m t D J (position 1 0 28 x.1)))

theorem pairJoint (freq : Code → ℕ) (m t D J : ℕ) :
    pairCell freq m t D J =
      jointSweep ((coldGroups freq).map (setLane 1)++(hotGroups freq).map (setLane 29))
        (pairTest m t D J) := by
  have eq : (coldGroups freq).map (setLane 1) ++ (hotGroups freq).map (setLane 29) =
      ten.map (groupOf 1 0 28 freq) := rfl
  rw [eq,pairCell]
  refine mapCodes 1 0 28 freq ten (fun _ t => t) _ _ ?_
  intro x L ok
  rw [restoreResidual ok]
  exact pointRestore m t D J _ _ ok.2.2

theorem pairCoefficient (freq : Code → ℕ) (m t D J : ℕ)
    (cn : span (coldGroups freq) ≤ 28) (hn : span (hotGroups freq) ≤ 28)
    (hm : m ≤ 28) (ht : t ≤ 28)
    (safeC : jointPack 29 1 ((coldGroups freq).map (setLane 1)) < 2^128)
    (safeH : jointPack 28 1 ((hotGroups freq).map (setLane 1)) < 2^128) :
    pairCell freq m t D J =
      lanePrice (coldGroups freq) 0 m D * lanePrice (hotGroups freq) 1 t J := by
  rw [pairJoint]
  apply pairRead _ _ _ _ _ _ cn hn hm ht _ _ safeC safeH
  · intro c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    exact (show ∀ k ∈ coldCodes,k.2.2.2=0 by decide) k hk
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  exact (show ∀ k ∈ hotCodes,k.2.2.2=1 by decide) k hk

#print axioms pairCoefficient
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
