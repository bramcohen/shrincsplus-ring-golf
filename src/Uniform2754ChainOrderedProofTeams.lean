import Uniform2754ChainOrderedProofCarrier40
import Uniform2754ChainOrderedProofFold
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}

namespace Fourth
variable {I J : Type} [DecidableEq I] [DecidableEq J]

def counts (V : Finset I) (R : I → Option Bool → ℚ) (F : ℕ → ℕ → ℚ) (a b : ℕ) :=
  ∑ T∈V.powerset,∑ K∈T.powerset,
    (∏ i∈V,R i (if i∈T then some (decide (i∈K)) else none)) * F (a+K.card) (b+(T.card-K.card))

theorem splitSet (V : Finset I) (f : Finset I → ℚ) {i : I} (hi : i∉V) :
    (∑ T∈(insert i V).powerset,f T) =
      (∑ T∈V.powerset,f T)+(∑ T∈V.powerset,f (insert i T)) := by
  have notin {T : Finset I} (h : T ∈ V.powerset) : i ∉ T := fun q => hi (mem_powerset.mp h q)
  rw [powerset_insert,sum_union,sum_image]
  · intro U hu T ht same
    simpa [notin hu,notin ht] using congrArg (fun S : Finset I => S.erase i) same
  rw [disjoint_left]
  intro S hS h
  obtain ⟨U,_,rfl⟩ := mem_image.mp h
  exact notin hS (mem_insert_self _ _)

theorem countsStep (V : Finset I) (R : I → Option Bool → ℚ) (F : ℕ → ℕ → ℚ) (a b : ℕ)
    {i : I} (hi : i∉V) :
    counts (insert i V) R F a b = R i none * counts V R F a b +
      R i (some false) * counts V R F a (b+1) + R i (some true) * counts V R F (a+1) b := by
  unfold counts
  rw [splitSet _ _ hi]
  simp only [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have it : i∉T := fun h => hi (mem_powerset.mp hT h)
  rw [splitSet T _ it]
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun K hK => ?_
  have sub := mem_powerset.mp hK
  have ik : i∉K := fun h => it (sub h)
  have small := card_le_card sub
  let g := fun (T K : Finset I) (j : I) => R j (if j∈T then some (decide (j∈K)) else none)
  have m : (∏ j∈V,g (insert i T) K j) = ∏ j∈V,g T K j := by
    refine prod_congr rfl fun j hj => ?_
    have ne : j≠i := fun e => hi (e ▸ hj)
    simp [g,ne]
  have n : (∏ j∈V,g (insert i T) (insert i K) j) = ∏ j∈V,g T K j := by
    refine prod_congr rfl fun j hj => ?_
    have ne : j≠i := fun e => hi (e ▸ hj)
    simp [g,ne]
  unfold g at m n
  simp only [prod_insert hi,m,n,if_neg it,if_pos (mem_insert_self _ _),decide_eq_false ik,
    decide_eq_true (mem_insert_self _ _),card_insert_of_notMem it,card_insert_of_notMem ik,
    show b+(T.card+1-K.card)=b+1+(T.card-K.card) by omega,
    show a+(K.card+1)=a+1+K.card by omega,Nat.add_sub_add_right]
  ring
#print axioms countsStep

theorem countsMap (V : Finset I) (R : J → Option Bool → ℚ) (F : ℕ → ℕ → ℚ)
    (a b : ℕ) (f : I ↪ J) :
    counts V (R ∘ f) F a b=counts (V.map f) R F a b := by
  induction V using Finset.induction_on generalizing a b with
  | empty => simp [counts]
  | @insert i V hi ih =>
    have key : f i∉V.map f := by simpa using hi
    rw [countsStep _ _ _ _ _ hi,map_insert,countsStep _ _ _ _ _ key,ih,ih,ih];rfl

theorem countsTally (V : Finset I) (R : I → Option Bool → ℚ) (W : I → Rates)
    (F : ℕ → ℕ → ℚ) (a b : ℕ) (p : ∀ i ∈ V,R i none=(W i).away ∧
      R i (some false)=(W i).away*(W i).fresh ∧ R i (some true)=(W i).joins) :
    counts V R F a b = tally V W F a b := by
  induction V using Finset.induction_on generalizing a b with
  | empty => simp [counts,tally,choices]
  | @insert i V hi ih =>
    have z : ∀ j∈V,R j none=(W j).away ∧
      R j (some false)=(W j).away*(W j).fresh ∧ R j (some true)=(W j).joins :=
      fun j h => p _ (mem_insert_of_mem h)
    obtain ⟨e,r,s⟩ := p i (mem_insert_self ..)
    rw [countsStep _ _ _ _ _ hi,tallyInsert _ _ _ _ _ hi,e,r,s,ih _ _ z,ih _ _ z,ih _ _ z]
    ring
#print axioms countsTally

def carried (F : ℕ → ℕ → ℚ) (a b : ℚ) (i j : ℕ) := a * F i j + b * F (i+1) j

theorem linear (V : Finset I) (W : I → Rates) (F : ℕ → ℕ → ℚ) (a b : ℚ) :
    tally V W (carried F a b) 0 0 = a*tally V W F 0 0 + b*tally V W F 1 0 := by
  unfold tally choices
  simp only [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun L _ => sum_congr rfl fun K _ => ?_
  simp only [carried,Nat.zero_add,show 1+L.card=L.card+1 by omega]
  ring
#print axioms linear

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Batch40
def fourRates (v : Population k n j x) (i : Fin n) : Rates :=
  ⟨v.unit i,premium v i true,plainRate v i none,premium v i false⟩

theorem chosenMap (z : Cover.Mark (Fin n)) (mz : z∈xs) (key : heads xs z.key=z) :
    univ.map (chosen xs z)=insert z.key (owners xs)ᶜ := by
  ext i
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    have u : chosen xs z j∈getLabel xs z := ((getLabel xs z).equivFin.symm j).property
    by_cases m : chosen xs z j∈owners xs
    · have a := (mem_filter.mp u).2 m
      exact mem_insert.mpr (Or.inl ((headSpec _ m).2.1.symm.trans (congrArg Cover.Mark.key a)))
    exact mem_insert_of_mem (mem_compl.mpr m)
  intro h
  have good : Fourth.allowed xs z i := by
    intro m
    rcases mem_insert.mp h with eq|bad
    · subst i;exact key
    exact False.elim (mem_compl.mp bad m)
  obtain ⟨j,q⟩ := represented z i good
  exact mem_map.mpr ⟨j,mem_univ _,q⟩

theorem sliceEq (v : Population k n p.val x) (e : realization k x p.val (span p.val) b xs)
    (lo : 36≤p.val) (z : Cover.Mark (Fin n)) (mz : z∈xs) :
    slice (p:=p) v xs z = tally (owners xs)ᶜ (fourRates v)
      (carried Coins.Forty.due (offFee p z.i) (carryPrice p z.i)) 0 0 := by
  have m := owns mz
  have less : z.i < min 11 (45-p.val) := (Cover.Band.Trail.after _ e z mz).1.1
  have key : heads xs z.key=z :=
    ((atMostTwo e (span_le _) _ m z mz rfl).resolve_right (fun h => by obtain ⟨_,u,_⟩ := h;omega)).symm
  let R := activePrice (p:=p) v xs
  let f := chosen xs z
  have A : slice (p:=p) v xs z=counts univ (R ∘ f) Coins.Forty.due 0 0 := by
    simp [slice,menu,counts,R,f]
  have B (a b : ℕ) : counts (owners xs)ᶜ R Coins.Forty.due a b =
      tally (owners xs)ᶜ (fourRates v) Coins.Forty.due a b := by
    apply countsTally
    intro i hi
    have ne := mem_compl.mp hi
    by_cases h : i∈v.C <;> simp [R,activePrice,ne,fourRates,plainRate,premium,h]
  have out : z.key ∉ (owners xs)ᶜ := fun h => mem_compl.mp h m
  rw [A,countsMap,chosenMap z mz key,countsStep _ _ _ _ _ out,B,B,B,linear]
  simp [R,activePrice,m,key,carryRate]
#print axioms sliceEq
end Batch40

end Fourth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
