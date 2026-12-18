import Alias29ContactsCloud
import Alias29ContactsDiscount
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts Contacts.Masks FastPairs
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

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
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
