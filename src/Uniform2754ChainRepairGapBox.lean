import Uniform2754ChainRepairGapRect
import Uniform2754HighSourceConditional
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut Uniform2754.HighSource
open _root_.Alias29.Digest (Ticket)
variable {k : Fin 3} {n : ℕ}
section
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
#print axioms localPrice
end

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
#print axioms volEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
