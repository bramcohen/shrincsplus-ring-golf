import Alias29ContactsActual
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 9500
variable {H : Type} [Fintype H] [DecidableEq H] (k : Fin 3) (a : H → Ticket)

def atCore (z : Core k) :=
  Lanes.mass (frames (helpers k a) (keys k a) (fun _ _ => false) (coreWord k z)) *
    observed k a (coreWord k z)

theorem perCore (z : Core k) :
    avg (fun v => avg (fun c => avg (fun d =>
      Masks.ind (ordinaryEvent k a ((draw k).symm (z,v,c,d)))))) = atCore k a z := by
  let : Nonempty (Event.Other k) := ⟨⟨0,by positivity⟩⟩
  let S := good (helpers k a) (keys k a) (coreWord k z)
  have h (v : Vector11) :
      avg (fun c => avg (fun d =>
        Masks.ind (ordinaryEvent k a ((draw k).symm (z,v,c,d))))) =
        if v ∈ S then observed k a (coreWord k z) else 0 := by
    rw [guardObserved]
    simp only [Masks.ind,eventSame,Equiv.apply_symm_apply,avgConst]
    by_cases m : v ∈ S
    · simp only [S] at m
      simp only [S,m,if_true,true_and]
    · simp only [S] at m
      simp only [S,m,if_false,false_and,avgConst]
  simp_rw [h]
  rw [atCore,←Paths.volume,avg,←sum_filter,filter_univ_mem,sum_const,nsmul_eq_mul]
  unfold S
  ring

theorem targetMean :
    avg (fun r : Ticket => Masks.ind (ordinaryEvent k a r)) = avg (atCore k a) := by
  rw [avgCongr (draw k)]
  rw [avgProd]
  apply congrArg avg
  funext z
  rw [avgProd,←perCore k a z]
  apply congrArg avg
  funext v
  rw [avgProd]

theorem coreInj : Function.Injective (coreWord k) := by
  intro x y e
  exact Prod.ext (Fin.ext (congrArg (fun z : Word44 => z.1.val) e)) (congrArg (fun z : Word44 => z.2) e)
theorem inCore (v : Word44) :
    v ∈ univ.image (coreWord k) ↔ v.1.val < Event.width k := by
  constructor
  · intro h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact z.1.isLt
  · intro h
    exact mem_image.mpr ⟨(⟨v.1.val,h⟩,v.2),mem_univ _,rfl⟩
def tariff (s : ℚ) (v : Word44) :=
  if v.1.val < Event.width k then s / Fintype.card (Core k) else 0
theorem tariffPos {s : ℚ} (hs : 0 ≤ s) (v : Word44) : 0 ≤ tariff k s v := by
  unfold tariff
  split <;> positivity

theorem tariffSum (s : ℚ) (f : Word44 → ℚ) :
    ∑ v, tariff k s v * f v = s * avg (fun z => f (coreWord k z)) := by
  have h : univ.filter (fun v : Word44 => v.1.val < Event.width k) = univ.image (coreWord k) :=
    by ext v; simp only [mem_filter,mem_univ,true_and,inCore]
  simp only [tariff,ite_mul,zero_mul,←sum_filter,h,sum_image (coreInj k).injOn,←mul_sum,avg]
  ring
theorem tariffTotal (s : ℚ) : ∑ v, tariff k s v = s := by
  let : Nonempty (Core k) := ⟨(⟨0,(Event.limits k).1⟩,fun _ => false)⟩
  simpa only [mul_one,avgConst] using tariffSum k s (fun _ => 1)

theorem throughTarget {s : ℚ} (hs : 0 ≤ s) :
    through k (tariff k s) (tariffPos k hs) a =
      s * avg (fun r : Ticket => Masks.ind (ordinaryEvent k a r)) := by
  rw [targetMean]
  let f (v : Word44) :=
    Lanes.mass (frames (helpers k a) (keys k a) (fun _ _ => false) v) * observed k a v
  refine Eq.trans ?_ (tariffSum k s f)
  simp only [through,Prefix.amount,zero_add]
  apply sum_congr rfl
  intro v _
  simp only [front,localPrefix,mul_assoc]
  rfl
#print axioms throughTarget
end
end Short2755.Primary.RootGame.Alias29.Reentry
