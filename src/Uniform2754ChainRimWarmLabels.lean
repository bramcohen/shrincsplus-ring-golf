import Uniform2754ChainRimWarmCore
import Uniform2754ChainRimAges
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run} {g : H → Status} {u : ℕ}
    {E G : Type} [Fintype E] [Fintype G] [DecidableEq G]

namespace Temperature
def hot (g : H → Status) (r : H → Choice) (b : H → Run) (j : darkLabels g r b) :=
  if b j.val = .dark then (0:ℕ) else 1

def fee (g : H → Status) (r : H → Choice) (b : H → Run) (j : darkLabels g r b) :=
  if b j.val = .dark then (if high g r b j = 1 then 4 else 1) else (8:ℕ)

theorem total (h : Clear g r b) :
    (∑ j, hot g r b j) = Fintype.card (darkLabels g r b) -
      ((Assignment.common r b).card + (Assignment.extra r b).card) := by
  have count : (univ.filter fun j : darkLabels g r b => b j.val = .dark).card =
      (eligibleLate b).card := by
    rw [←card_image_of_injective _ (Subtype.val_injective (p:=fun j => ¬BatchData.active g r b j))]
    congr 1
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    intro hi
    exact mem_image.mpr ⟨⟨i,h _ hi⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩
  have eq : (∑ j, hot g r b j) + (eligibleLate b).card = Fintype.card (darkLabels g r b) := by
    have e : (∑ j : darkLabels g r b, if b j.val = .dark then (1:ℕ) else 0) = (eligibleLate b).card := by
      rw [←sum_filter];simp [count]
    rw [←e,←sum_add_distrib]
    trans ∑ _ : darkLabels g r b,(1:ℕ)
    · refine sum_congr rfl ?_
      intro i _
      unfold hot
      split <;> rfl
    simp
  have sub := card_le_card (commonSub r b)
  rw [Assignment.extra,card_sdiff_of_subset (commonSub r b)]
  omega

theorem cap {p : H → Run} (ok : Well 7 g) (hr : p ∈ Wide.available u 7 g)
    (j : darkLabels g (Choice.plain ∘ p) b) :
    Warm.basicWeight (status g (Choice.plain ∘ p) b j.val) 1 true ≤
      (fee g (Choice.plain ∘ p) b j:ℚ) / 2048 := by
  have dark : (status g (Choice.plain ∘ p) b j.val).live ≠ true := j.property
  simp only [Warm.basicWeight,if_true,Warm.assigned,if_neg dark,one_mul,Warm.density]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Nat.cast_le.mpr
  unfold fee high
  by_cases h : b j.val = .dark
  · rw [if_pos h]
    have e : status g (Choice.plain ∘ p) b j.val = Cohorts.moved 7 g p j.val := by
      simp only [status,Wide.plainAfter,h,Status.after,Choice.shape,if_true];rfl
    rw [e]
    have well := wellStep ok p hr
    have q : History2754Arrival.regular 8 (Cohorts.moved 7 g p j.val) := well.ready j.val
    cases t : Cohorts.moved 7 g p j.val with
    | pending | centered => decide
    | released a i w m =>
      rw [t] at q
      have ha : a < 8 := q.1
      have mk : ¬(w=4 ∧ m=true) := by
        rintro ⟨rfl,rfl⟩
        have := well.plain j.val a i 4 t
        omega
      simp only [Warm.units,endUnits,if_pos (show a≤7 ∧ ¬(w=4 ∧ m=true) from ⟨by omega,mk⟩)]
      split <;> decide
  rw [if_neg h]
  cases status g (Choice.plain ∘ p) b j.val <;> simp only [Warm.units] <;> (try split_ifs) <;> omega

theorem hotHigh (j : darkLabels g r b) (on : b j.val ≠ .dark) :
    high g r b j = 1 := by
  have nonlive : (status g r b j.val).live ≠ true := j.property
  unfold high
  simp only [status,Wide.plainAfter,Status.after] at nonlive ⊢
  rw [if_neg (show (Choice.plain (b j.val)).shape ≠ .dark from on)] at nonlive ⊢
  by_cases c : ((Choice.plain (b j.val)).shape.atSlot 3).live = true
  · rw [if_pos c] at nonlive
    exact (nonlive rfl).elim
  rw [if_neg c,endUnits]
  split_ifs <;> omega

variable [DecidableEq D] [DecidableEq E]
    (h : Clear g r b) (B : Finset G)
    (x : Side (D ⊕ E) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)

local notation "row0" => (Assignment.pack B x)
local notation "ts" => (later h row0)
local notation "idle0" => (rest (Function.Embedding.trans (Prod.fst x) (pool h)) ts)

theorem hotLeft :
    (∑ j ∈ idle0, hot g r b j) = Fintype.card (darkLabels g r b) -
      ((Assignment.common r b).card + (Assignment.extra r b).card) := by
  have none (n : ↥(Assignment.common r b)) : hot g r b (pool h n) = 0 :=
    if_pos (mem_filter.mp (commonSub r b n.property)).2
  have noLate (i : G) : hot g r b (ts i) = 0 := by
    apply if_pos
    exact (mem_filter.mp ((sideRange (commonSub r b) _).mpr ⟨(row0).2 i,rfl⟩)).2
  rw [idleSum h B x,total h]
  simp only [none,noLate,sum_const_zero,Nat.sub_zero]

def tiers (n k t : ℕ) :=
  List.replicate t (unspentFee 8) ++
    (List.replicate (k-t) (unspentFee 4) ++ List.replicate (n-k) (unspentFee 1))

theorem shape (j : darkLabels g r b) :
    (hot g r b j = 1 ∧ high g r b j = 1 ∧ fee g r b j = 8) ∨
    (hot g r b j = 0 ∧ high g r b j = 1 ∧ fee g r b j = 4) ∨
    (hot g r b j = 0 ∧ high g r b j = 0 ∧ fee g r b j = 1) := by
  by_cases h : b j.val = .dark
  · simp only [hot,fee,if_pos h,high]
    split_ifs <;> simp_all
  exact Or.inl ⟨if_neg h,hotHigh j h,if_neg h⟩

def dormant (g : H → Status) (r : H → Choice) (b : H → Run)
    (j : darkLabels g r b) := unspentFee (fee g r b j)

theorem ternary (L : List (darkLabels g r b)) :
    let k := (L.map (high g r b)).sum
    let t := (L.map (hot g r b)).sum
    t ≤ k ∧ k ≤ L.length ∧
      (L.map (dormant g r b)).Perm (tiers L.length k t) := by
  induction L with
  | nil => exact ⟨le_rfl,le_rfl,List.Perm.nil⟩
  | cons j l ih =>
    let t := (l.map (hot g r b)).sum
    let k := (l.map (high g r b)).sum
    obtain ⟨ht,hk,ih⟩ := ih
    change t ≤ k at ht
    change k ≤ l.length at hk
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    change _ + t ≤ _ + k ∧ _ + k ≤ _ ∧ _
    unfold tiers at ih ⊢
    rcases shape j with ⟨a,c,e⟩ | ⟨a,c,e⟩ | ⟨a,c,e⟩
    all_goals
      rw [a,c]
      refine ⟨by omega,by omega,?_⟩
      rw [show dormant g r b j = _ from congrArg unspentFee e]
      refine (List.Perm.cons _ ih).trans ?_
    · change List.Perm _ (List.replicate (1+t) _ ++
        (List.replicate (1+k-(1+t)) _ ++ List.replicate (l.length+1-(1+k)) _))
      rw [show 1+k-(1+t)=k-t by omega,show l.length+1-(1+k)=l.length-k by omega,
        Nat.add_comm 1 t,List.replicate_succ,List.cons_append]
    · change List.Perm _ (List.replicate (0+t) _ ++
        (List.replicate (1+k-(0+t)) _ ++ List.replicate (l.length+1-(1+k)) _))
      rw [zero_add,show 1+k-t=k-t+1 by omega,show l.length+1-(1+k)=l.length-k by omega,
        List.replicate_succ,List.cons_append]
      exact List.perm_middle.symm
    · change List.Perm _ (List.replicate (0+t) _ ++
        (List.replicate (0+k-(0+t)) _ ++ List.replicate (l.length+1-(0+k)) _))
      rw [zero_add,zero_add,show l.length+1-k=l.length-k+1 by omega,List.replicate_succ,
        ←List.append_assoc]
      rw [←List.append_assoc]
      exact List.perm_middle.symm

theorem grouped :
    ((idle0).toList.map (dormant g r b)).Perm
      (tiers (Fintype.card (darkLabels g r b) -
         (Fintype.card (D ⊕ E) + Fintype.card G - (earlyShared x).card))
       ((∑ j,high g r b j) - (∑ n ∈ Assignment.support x,high g r b (pool h n)) -
        B.card)
       (Fintype.card (darkLabels g r b) -
         ((Assignment.common r b).card + (Assignment.extra r b).card))) := by
  have rest := (ternary (g:=g) (r:=r) (b:=b) (idle0).toList).2.2
  rw [←List.sum_toFinset (hot g r b) (idle0).nodup_toList,
      ←List.sum_toFinset (high g r b) (idle0).nodup_toList,
      toList_toFinset,length_toList,hotLeft h B x,idleCount h B x,idleSum h B x] at rest
  have ex (i : G) (hi : i ∈ B) : high g r b (ts i) = 1 := by
    apply highExtra
    change nextSide (Assignment.common r b) (eligibleLate b) ((row0).2 i) ∈ Assignment.extra r b
    rw [readPack,dif_pos hi]
    exact (x.2.2 ⟨i,hi⟩).property
  have eq : (∑ i ∈ B,high g r b (ts i)) = B.card := by
    have hx : (∑ i ∈ B,high g r b (ts i)) = ∑ _ ∈ B,(1:ℕ) := Finset.sum_congr rfl ex
    simpa using hx
  rw [eq] at rest
  exact rest
#print axioms grouped

