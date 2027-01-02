import Uniform2754ChainRepairGapClamp
import Uniform2754ChainRepairGapPatch
import Uniform2754ChainRepairGapResample
import Uniform2754HighSourceConditional
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {A : Type} [Fintype A] [Nonempty A]
theorem disintegrate (p : A → A → A) (I : A → Prop)
    (invol : ∀ x y,p (p x y) (p y x)=x)
    (hold : ∀ x y,I (p x y) ↔ I x)
    (k : A → A) (f : A → ℚ)
    (lock : ∀ x y,I x → p x y=k y) :
    (avg fun x => Masks.ind (I x))*avg (fun x => f (k x)) =
      avg (fun x => Masks.ind (I x)*f x) := by
  let e : A × A ≃ A × A := {
    toFun := fun x => (p x.1 x.2,p x.2 x.1)
    invFun := fun x => (p x.1 x.2,p x.2 x.1)
    left_inv := fun x => Prod.ext (invol x.1 x.2) (invol x.2 x.1)
    right_inv := fun x => Prod.ext (invol x.1 x.2) (invol x.2 x.1) }
  have h := avgCongr e (fun v => Masks.ind (I v.1)*f v.1)
  rw [avgProd (A:=A) (B:=A),avgProd (A:=A) (B:=A)] at h
  simp only [avgConst,e,Equiv.coe_fn_symm_mk,hold] at h
  rw [h,←avgRight]
  refine congrArg avg (funext fun x => ?_)
  rw [←avgTimes]
  refine congrArg avg (funext fun y => ?_)
  by_cases u : I x
  · rw [lock x y u]
  simp [Masks.ind,u]

theorem indProd (I J : Prop) : Masks.ind (I ∧ J)=Masks.ind I*Masks.ind J := by
  unfold Masks.ind
  split_ifs <;> first | norm_num;done | tauto
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
variable {k : Fin 3} {H : Type} [Fintype H] [DecidableEq H]

def sameCore (t : ℕ) (z : Core k) (y : Core k) : Prop :=
  y.1=z.1 ∧ ∀ i : Fin 44,i.val<t → y.2 i=z.2 i

def sameRanks (c : ℕ) (r s : Ranks H) : Prop :=
  ∀ i : Fin 11,i.val<c → s.1 i=r.1 i ∧ s.2 i=r.2 i

theorem shell (t : ℕ) (z : Core k) (f : Core k → ℚ) :
    (avg fun y => Masks.ind (sameCore t z y))*avg (fun y => f (patchCore t z y)) =
      avg (fun y => Masks.ind (sameCore t z y)*f y) := by
  let : Nonempty (Core k) := ⟨(draw k (Classical.arbitrary _)).1⟩
  refine disintegrate (patchCore t) _ (double t) ?_ _ _ ?_
  · intro x y
    simp only [sameCore,patchCore]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun u => by rw [if_pos u]
  intro x y h
  refine Prod.ext h.1 ?_
  funext i
  simp only [patchCore]
  split
  · exact h.2 i (by assumption)
  rfl

theorem rankShell (c : ℕ) (r : Ranks H) (f : Ranks H → ℚ) :
    (avg fun s => Masks.ind (sameRanks c r s))*avg (fun s => f (clamp c r s)) =
      avg (fun s => Masks.ind (sameRanks c r s)*f s) := by
  let : Nonempty (Ranks H) := ⟨r⟩
  refine disintegrate (clamp c) _ ?_ ?_ _ _ ?_
  · intro x y
    apply Prod.ext <;> funext i <;> simp only [clamp] <;> split <;> rfl
  · intro x y
    simp only [sameRanks,clamp]
    exact forall_congr' fun i => forall_congr' fun u => by simp [u]
  intro x y h
  apply Prod.ext <;> funext i <;> by_cases e : i.val<c
  all_goals first | simp [clamp,e,(h i e).1,(h i e).2] | simp [clamp,e]
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
variable {k : Fin 3} {n : ℕ}
def priorDuty (z : Core k) (b : ℕ) (e : Bool) (a : Fin n → Core k) :=
  e=true → 0<4*b ∧ supply (routeOf k z) (routeOf k ∘ a) (4*b)

theorem lastBefore (z : Core k) (b : ℕ) (e : Bool) (a : Fin n → Core k) (r : Ranks (Fin n)) :
    before (routeOf k z) (routeOf k ∘ a) b b e r ↔ priorDuty z b e a :=
  ⟨And.left,fun u => ⟨u,fun t l d => by omega⟩⟩

def volume (j b : ℕ) (z : Core k) (r : Ranks (Fin n)) :=
  (avg fun s => Masks.ind (sameRanks b r s))*(avg fun y => Masks.ind (sameCore (j+1) z y))

theorem enterEq (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (a : Fin n → Core k) (P : Occurrence) :
    entered (routeOf k z) b (resample k n j P z) b r e (routeOf k ∘ a) =
      Masks.ind (priorDuty z b e a) * avg (fun s =>
        avg fun y => observedAt k n P (patchCore (j+1) z y) a (clamp b r s)) := by
  have q : fromPath k ∘ (routeOf k ∘ a)=a := by funext m;simp [fromRoute]
  rw [entered,←avgTimes]
  refine congrArg avg (funext fun s => ?_)
  simp only [localFee,resample,q,lastBefore,Masks.ind]
  split <;> simp

theorem weighted (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (a : Fin n → Core k) (P : Occurrence) :
    volume j b z r * entered (routeOf k z) b (resample k n j P z) b r e (routeOf k ∘ a) =
    Masks.ind (priorDuty z b e a) * avg (fun s => Masks.ind (sameRanks b r s) *
      avg (fun y => Masks.ind (sameCore (j+1) z y) * observedAt k n P y a s)) := by
  rw [enterEq,mul_left_comm,volume,mul_assoc,←avgTimes]
  refine congrArg (Masks.ind (priorDuty z b e a) * ·) ?_
  have sw (s : Ranks (Fin n)) := shell (j+1) z (fun y => observedAt k n P y a s)
  simp_rw [←sw]
  exact rankShell b r (fun s => (avg fun y => Masks.ind (sameCore (j+1) z y)) *
    avg fun y => observedAt k n P (patchCore (j+1) z y) a s)
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut Uniform2754.HighSource
open _root_.Alias29.Digest (Ticket)
variable {k : Fin 3} {n : ℕ}

def gate (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (S : Fin n → Finset (Core k)) (y : Core k) (a : Fin n → Core k) (s : Ranks (Fin n)) :=
  a∈Fintype.piFinset S ∧ priorDuty z b e a ∧ sameRanks b r s ∧ sameCore (j+1) z y

def localEvent (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (S : Fin n → Finset (Core k)) (P : Occurrence) (x : Ticket) (h : Bucket n) :=
  let y := reorder k n (h,x)
  gate j b z e r S y.1 y.2.1 y.2.2.1 ∧ P k n h x

theorem localMean (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (S : Fin n → Finset (Core k)) (P : Occurrence) :
    avg (fun x => probability (localEvent j b z e r S P x)) =
      avg (fun y => avg (fun a => avg (fun s =>
        Masks.ind (gate j b z e r S y a s)*observedAt k n P y a s))) := by
  unfold probability
  rw [swapAvg,←avgProd (f:=fun y : Bucket n × Ticket =>
    Masks.ind (localEvent j b z e r S P y.2 y.1)),avgCongr (reorder k n),avgProd (A:=Core k)]
  simp only [avgProd (A:=Fin n → Core k),avgProd (A:=Ranks (Fin n)),
    localEvent,Prod.mk.eta,Equiv.apply_symm_apply,indProd,avgTimes,observedAt,Cut.event]

theorem localPrice (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (S : Fin n → Finset (Core k)) (P : Occurrence) :
    avg (fun x => probability (localEvent j b z e r S P x)) =
      volume j b z r * (∑ a∈Fintype.piFinset S,
        entered (routeOf k z) b (resample k n j P z) b r e (routeOf k ∘ a)) /
        (Fintype.card (Fin n → Core k):ℚ) := by
  rw [localMean,swapAvg (A:=Core k) (B:=Fin n → Core k),mul_sum]
  conv_lhs => rw [avg]
  refine congrArg (· / (Fintype.card (Fin n → Core k):ℚ)) ?_
  rw [←sum_subset (subset_univ (Fintype.piFinset S)) (by
    intro a _ h
    simp only [gate,h,false_and,Masks.ind,if_false,zero_mul,avg,sum_const_zero,zero_div])]
  refine sum_congr rfl fun a h => ?_
  rw [weighted,swapAvg (A:=Core k) (B:=Ranks (Fin n))]
  simp only [gate,h,true_and,indProd,mul_assoc,avgTimes]
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut Uniform2754.HighSource
open _root_.Alias29.Digest (Ticket)
variable {k : Fin 3} {n : ℕ}
def pin (b : ℕ) (v u : Vector11) :=
  ∀ i : Fin 11,i.val<b → u i=v i

def ownerRank (b : ℕ) (r : Ranks (Fin n)) (a : Fin n) (v : Vector11) :=
  pin b (fun i => r.1 i a) v

def ownerCore (k : Fin 3) (u : Finset (Core k)) (a : Vector11 → Prop) (x : Ticket) :=
  (draw k x).1∈u ∧ a (draw k x).2.1

def targetCore (j b : ℕ) (z : Core k) (v : Vector11) (x : Ticket) :=
  sameCore (j+1) z (draw k x).1 ∧ pin b v (draw k x).2.1

theorem boxEq (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (S : Fin n → Finset (Core k)) (P : Occurrence) (x : Ticket) (h : Bucket n) :
    localEvent j b z e r S P x h ↔
      targetCore j b z r.2 x ∧
      history (fun a => ownerCore k (S a) (ownerRank b r a)) h ∧
      priorDuty z b e (fun a => (draw k (h a)).1) ∧ P k n h x := by
  simp only [localEvent,reorder,Equiv.coe_fn_mk,drawAll,gate,sameRanks,
    Fintype.mem_piFinset,targetCore,pin,history,ownerCore,ownerRank]
  constructor
  · rintro ⟨⟨m,u,v,w⟩,q⟩
    exact ⟨⟨w,fun i l => (v i l).2⟩,fun a => ⟨m a,fun i l => congrFun (v i l).1 a⟩,u,q⟩
  rintro ⟨⟨w,t⟩,m,u,q⟩
  exact ⟨⟨fun a => (m a).1,u,fun i l => ⟨funext fun a => (m a).2 i l,t i l⟩,w⟩,q⟩

def everything : Occurrence := fun _ _ _ _ => True

theorem volEq (j b : ℕ) (z : Core k) (r : Ranks (Fin n)) :
    probability (targetCore j b z r.2) *
      (∏ a, probability (fun x : Ticket => ownerRank b r a (draw k x).2.1)) =
    volume j b z r := by
  let : Nonempty (Core k) := ⟨z⟩
  let : Nonempty (Ranks (Fin n)) := ⟨r⟩
  let : Nonempty (Extras k n) := ⟨(reorder k n (fun _ => Classical.arbitrary _,Classical.arbitrary _)).2.2.2⟩
  have v := localMean j b z false r (fun _ => univ) everything
  have he (x : Ticket) (h : Bucket n) :
      localEvent j b z false r (fun _ => univ) everything x h ↔
        targetCore j b z r.2 x ∧ history (fun a x => ownerRank b r a (draw k x).2.1) h := by
    rw [boxEq];simp [ownerCore,history,priorDuty,everything]
  have h1 : avg (fun x => probability (localEvent j b z false r (fun _ => univ) everything x)) =
      probability (targetCore j b z r.2) *
      (∏ a, probability (fun x : Ticket => ownerRank b r a (draw k x).2.1)) := by
    rw [←historyProb]
    unfold probability
    simp only [he,indProd,avgTimes,avgRight]
  rw [h1] at v
  refine v.trans ?_
  have g (y : Core k) (a : Fin n → Core k) (s : Ranks (Fin n)) :
      gate j b z false r (fun _ => univ) y a s ↔ sameRanks b r s ∧ sameCore (j+1) z y := by
    simp [gate,priorDuty,Fintype.mem_piFinset]
  have w (y : Core k) (a : Fin n → Core k) (s : Ranks (Fin n)) :
      observedAt k n everything y a s=1 := by simp [observedAt,Cut.event,everything,Masks.ind,avgConst]
  simp only [g,w,mul_one,indProd,avgRight,avgTimes,avgConst,volume]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
