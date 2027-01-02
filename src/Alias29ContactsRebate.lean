import Alias29ContactsCloud
import Alias29ContactsDiscount
import Alias29ContactsCells
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts Contacts.Masks FastPairs
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
section
def delta (g : ℚ) := g - g^2

theorem counted (a b : End) :
    delta (Masks.pass uniform (realize 0) (both a b)) =
      (rebate (countBoth a b) : ℚ) / 1020^2 := by
  have h : countBoth a b ≤ 1020 := by
    rewrite [countActual]
    refine le_trans (sum_le_sum (g:=fun _ => (1:ℕ)) (fun i _ => ?_)) ?_
    · split <;> omega
    · rw [sum_const,card_univ,cardColumn];decide
  have hh : Masks.pass uniform (realize 0) (both a b) = (countBoth a b : ℚ)/1020 := by
    rewrite [Masks.pass,countActual]
    push_cast
    rewrite [sum_div]
    apply sum_congr rfl
    intro i _
    unfold uniform Masks.ind
    split <;> ring
  rewrite [hh,delta,rebate,Nat.cast_mul,Nat.cast_sub h]
  push_cast
  ring

theorem directions (d : Site) :
    (∑ i : Column, ∑ j : Column, rebate (countBoth (realize 0 i) (realize d j))) =
      groupedPrice scoreF d := by
  have perm (f : Column → ℕ) : (∑ i,f i) = ∑ r : Rank, ∑ u : Bool, ∑ v : Bool, f (u,v,r) := by
    simp_rw [Fintype.sum_prod_type]
    rewrite [sum_comm (s:=(univ : Finset Rank))]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
  simp_rw [perm]
  unfold groupedPrice scoreF directional
  refine sum_congr rfl fun i _ => ?_
  rewrite [sum_comm (s:=(univ : Finset Rank))]
  refine sum_congr rfl fun u _ => ?_
  rewrite [sum_comm (s:=(univ : Finset Rank))]
  rfl

theorem directionDelta (d : Site) : (∑ i : Column, ∑ j : Column,
    delta (Masks.pass uniform (realize 0) (both (realize 0 i) (realize d j)))) =
      (groupedPrice scoreF d : ℚ)/1020^2 := by
  rewrite [←directions]
  simp_rw [counted,←sum_div,←Nat.cast_sum]

def pairEq {I : Type} : I × I ≃ (Bool → I) where
  toFun p v := if v then p.2 else p.1
  invFun f := (f false,f true)
  left_inv p := rfl
  right_inv f := by funext b;cases b <;> rfl

theorem pairAverage {I : Type} [Fintype I] (μ : Bool → I → ℚ) (g : I → End)
    (F : (Bool → End) → ℚ) :
    Masks.average μ (fun _ => g) F =
    ∑ i : I, ∑ j : I, μ false i * μ true j * F (both (g i) (g j)) := by
  rewrite [Masks.average,←Equiv.sum_comp pairEq,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e : (fun v => g (pairEq (i,j) v)) = both (g i) (g j) := by
    funext v;cases v <;> rfl
  rewrite [e,Fintype.prod_bool,mul_comm (μ true _)]
  rfl

theorem deltaFormula (w : Bool → Site → ℚ) :
    moment 0 w 1 - moment 0 w 2 =
    ∑ d : Site, ∑ e : Site, w false d * w true e / 1020^2 *
      ∑ i : Column, ∑ j : Column, delta (Masks.pass uniform (realize 0)
        (both (realize d i) (realize e j))) := by
  let F := fun (g : Bool → End) => delta (Masks.pass uniform (realize 0) g)
  have eq : moment 0 w 1 - moment 0 w 2 =
      Masks.average (draws w) (fun _ i => realize i.1 i.2) F := by
    unfold moment Masks.average F delta decode
    simp only [pow_one,mul_sub,sum_sub_distrib]
  rewrite [eq,pairAverage]
  simp_rw [Fintype.sum_prod_type (α₁:=Site) (α₂:=Column)]
  refine sum_congr rfl fun d _ => ?_
  rewrite [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp_rw [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold draws perColumn F
  rw [cardColumn]
  push_cast
  ring

#print axioms deltaFormula
end

theorem fixedFill (s : Site) : fill 0 1 0 s = if s=0 then 1 else 0 := by
  simp [fill]

theorem otherFill (s : Site) : fill 0 0 (1/6) s = if s ∈ shifts then 1/6 else 0 := by
  have h : regions 0 = shifts := by simp [regions]
  unfold fill
  rw [h]
  split_ifs <;> norm_num

theorem loneAverage (F : (Unit → End) → ℚ) :
    Masks.average (draws (fun _ : Unit => fill 0 1 0)) decode F =
    Masks.average (fun _ : Unit => uniform) (fun _ => realize 0) F := by
  have eval {I : Type} [Fintype I] (w : Unit → I → ℚ) (g : Unit → I → End) :
      Masks.average w g F = ∑ i, w () i * F (fun _ => g () i) := by
    let e : (Unit → I) ≃ I := ⟨fun f => f (),fun i _ => i,by intro f;funext j;cases j;rfl,by intro i;rfl⟩
    apply Fintype.sum_equiv e
    intro t
    have u : (fun h => g h (t h)) = (fun _ : Unit => g () (t ())) := by
      funext h;cases h;rfl
    simp only [u,Fintype.prod_unique]
    rfl
  rewrite [eval,eval,Fintype.sum_prod_type]
  rw [sum_eq_single 0]
  · apply sum_congr rfl
    intro i _
    simp only [draws,perColumn,uniform,fixedFill,cardColumn,decode,if_true,Nat.cast_ofNat]
  · intro d _ e
    simp [draws,perColumn,fixedFill,e]
  · simp

theorem loneSecond : secondCond 1 0 = 5640/1020^3 := by
  have e := secondFlat 0 (fun _ : Unit => fill 0 1 0) (fun _ => 0) (fun _ => fillFlat ..)
  rewrite [moment,loneAverage,secondSingle] at e
  refine Eq.trans ?_ e.symm
  unfold secondCond pairPrice
  simp_rw [twoPrice,fillCenter]
  simp

def kPair (v : Bool) : ℕ := if v then 1 else 2
def rPair (v : Bool) : ℕ := if v then 1 else 0
def alphaPair (v h : Bool) : ℚ := if v && h then 0 else 1
def pPair (v h : Bool) : ℚ := if v && h then 1/6 else 0
def posPair (v h : Bool) := fill 0 (alphaPair v h) (pPair v h)

theorem pairCost (v : Bool) (c : HitKey) :
    (∏ h, price c (alphaPair v h) (pPair v h)) =
      price c 1 0 ^ kPair v * price c 0 (1/6) ^ rPair v := by
  cases v <;> simp [kPair,rPair,alphaPair,pPair,sq,mul_comm]

theorem pairMoment (v : Bool) :
    firstCond (kPair v) (rPair v) - secondCond (kPair v) (rPair v) =
    moment 0 (posPair v) 1 - moment 0 (posPair v) 2 := by
  have h (i) : Flat (posPair v i) 0 (pPair v i) := fillFlat ..
  rewrite [firstFlat 0 _ _ h,secondFlat 0 _ _ h]
  unfold firstCond secondCond singlePrice pairPrice posPair
  simp_rw [fillCenter,onePrice,twoPrice,pairCost]

theorem pairDelta (v : Bool) :
    firstCond (kPair v) (rPair v) - secondCond (kPair v) (rPair v) =
    ∑ d : Site, posPair v true d / 1020^2 * ((groupedPrice scoreF d : ℚ)/1020^2) := by
  rewrite [pairMoment,deltaFormula]
  have h (s) : posPair v false s = if s=0 then 1 else 0 := by
    simp [posPair,alphaPair,pPair,fixedFill]
  rewrite [sum_eq_single 0]
  · refine sum_congr rfl fun d _ => ?_
    rw [h,if_pos rfl,one_mul,directionDelta]
  · intro d _ ne
    simp only [h,if_neg ne,zero_mul,zero_div,sum_const_zero]
  · simp


theorem centerExpansion (g : Site → ℕ) :
    (∑ d : Site, posPair false true d / 1020^2 * ((g d : ℚ)/1020^2)) =
      (g 0 : ℚ)/1020^4 := by
  have h (s) : posPair false true s = if s=0 then 1 else 0 := fixedFill s
  rewrite [sum_eq_single 0]
  · rewrite [h,if_pos rfl]
    ring
  · intro d _ ne
    rw [h,if_neg ne,zero_div,zero_mul]
  · simp

theorem doubleCenter : firstCond 2 0 - secondCond 2 0 = 71034368512/1020^4 := by
  refine (pairDelta false).trans ((centerExpansion (groupedPrice scoreF)).trans ?_)
  rewrite [discounts.1]
  norm_num

theorem oneEach : firstCond 1 1 - secondCond 1 1 = 129751688324/(6*1020^4) := by
  have h (s) : posPair true true s = if s ∈ shifts then 1/6 else 0 := otherFill s
  refine Eq.trans (pairDelta true) ?_
  have t (d : Site) : posPair true true d / 1020^2 * ((groupedPrice scoreF d : ℚ)/1020^2) =
      if d ∈ shifts then (groupedPrice scoreF d : ℚ)/(6*1020^4) else 0 := by
    rewrite [h]
    split <;> ring
  simp_rw [t]
  rewrite [←sum_filter,filter_mem_eq_inter,univ_inter,←sum_div,←Nat.cast_sum,discounts.2]
  norm_num

#print axioms loneSecond
#print axioms doubleCenter
#print axioms oneEach
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
