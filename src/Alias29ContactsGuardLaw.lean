import Alias29ContactsGuardSeries
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]
def couple : (H → Site) × (H → Column) ≃ Sample H where
  toFun x j := (x.1 j,x.2 j)
  invFun y := (fun j => (y j).1,fun j => (y j).2)
  left_inv _ := rfl
  right_inv _ := rfl
def momentAt (x : Site) (e : H → Site) (d : ℕ) :=
  avg (fun c : H → Column => (PhysicalRanks.fraction x (couple (e,c)))^d)

theorem momentPositive (x : Site) (e : H → Site) (d : ℕ) : 0 ≤ momentAt x e d := by
  unfold momentAt avg
  exact div_nonneg (sum_nonneg (fun _ _ => pow_nonneg (fractionPos ..) _)) (by positivity)

theorem momentEq (x : Site) (w : H → Site → ℚ) (d : ℕ) :
    PhysicalRanks.moment x w d =
      ∑ e, (∏ j, w j (e j)) * momentAt x e d := by
  rw [PhysicalRanks.moment,Masks.average,←couple.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [momentAt,avg,Fintype.card_fun,Nat.cast_pow,sum_div,mul_sum]
  apply sum_congr rfl
  intro c _
  change (∏ j, w j (e j) / (Fintype.card Column:ℚ)) *
    (PhysicalRanks.fraction x (couple (e,c)))^d = _
  rw [prod_div_distrib,prod_const,card_univ]
  ring

variable (p : X → Path)
def sitesOf (a : H → X) (j : H) := (p (a j)).site 44

theorem countProjection (S : H → Finset X) (V : (H → Site) → ℚ) :
    (∑ a ∈ Fintype.piFinset S, V (sitesOf p a)) =
    ∑ e, (∏ j, (countSite p (S j) (e j):ℚ))*V e := by
  rw [←sum_fiberwise (s:=Fintype.piFinset S) (g:=sitesOf p)]
  apply sum_congr rfl
  intro e _
  let t (j : H) := (S j).filter fun x => (p x).site 44=e j
  have f : (Fintype.piFinset S).filter (fun a => sitesOf p a=e) = Fintype.piFinset t := by
    ext a
    simp only [mem_filter,Fintype.mem_piFinset,t,sitesOf,funext_iff,forall_and]
  have d : (∏ j, (countSite p (S j) (e j):ℚ)) =
      ((Fintype.piFinset t).card:ℚ) := by rw [Fintype.card_piFinset,Nat.cast_prod];rfl
  rw [d,←f,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun a ha => congrArg V (mem_filter.mp ha).2

variable {u : ℕ} {S : H → Finset X} {key : X → Fin u} {w : Path}
  {g : H → Stage} {M : H → ℚ} (o : Overlay 11 g)
theorem boundedMoment (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, History p key w (S j) 11 (M j) (g j)) (sq : Bool) :
    (∑ a ∈ Fintype.piFinset S, momentAt (w.site 44) (sitesOf p a) (if sq then 2 else 1)) ≤
      (∏ j, M j)*quoteRate (Fintype.card H) o.count sq := by
  let site := w.site 44
  let W := fun j => distribution p (S j) (M j) site
  have a := physicalPacked site W (liveMass g) (guardMass o) (terminalBounds o hu hw old)
  have b : PhysicalRanks.moment site W (if sq then 2 else 1) ≤
      quoteRate (Fintype.card H) o.count sq := by
    cases sq
    · exact a.1.trans (caps o).1
    exact a.2.trans (caps o).2
  have nz (j) := (Nat.cast_nonneg _).trans (totalHistory hu hw (old j))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (prod_nonneg fun j _ => nz j))
  rw [countProjection p S (fun e => momentAt (w.site 44) e (if sq then 2 else 1)),
    momentEq,mul_sum]
  apply sum_le_sum
  intro e _
  rw [←mul_assoc,←prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => by positivity)
    (fun j _ => (terminalLaw hu hw (old j)).2 (e j))) (momentPositive ..)
#print axioms boundedMoment
end
end Short2755.Primary.RootGame.Alias29.Reentry
