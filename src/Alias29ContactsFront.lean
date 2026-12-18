import Alias29ContactsNormalized
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000

variable {H : Type} [Fintype H] [DecidableEq H] (k : Fin 3)
  (x : Word44 → ℚ) (hx : ∀ v, 0 ≤ x v)
def front (a : H → Core k) (y : Strip H) :=
  localPrefix (paths (routeOf k ∘ a)) (stripDigits y) (fun _ _ => false)
    (guardData (routeOf k ∘ a)) x hx
def totalFront (a : H → Core k) (y : Strip H) := ∑ v, (front k x hx a y).bound v

theorem wholeFront (hq : Fintype.card H ≤ 28)
    {c : ℚ} (hc : 0 < c) (small : ∀ v, x v ≤ c)
    (off : ∀ v, Event.width k ≤ v.1.val → x v = 0)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (price : ∀ b < 11, Step H (Event.width k) b (F b) (F (b+1)))
    (last : ∀ s i, i ≤ 65 → endPrice (Fintype.card H) c s i / c ≤ F 11 s i) :
    avg (fun a : H → Core k => avg (totalFront k x hx a)) ≤
    (∑ v, x v) * (ownerNumerator (Event.width k) (Fintype.card H) (F 0) /
      (Event.width k:ℚ)^Fintype.card H) := by
  unfold totalFront
  simp_rw [avgSeries]
  rw [sum_mul]
  apply sum_le_sum
  intro v _
  by_cases hu : v.1.val < Event.width k
  · exact normalized (routeOf k) Prod.fst v (widthOK k) hu (canonical k) (coreSize k)
      hq x hx hc (small v) nz price last
  have e := off v (le_of_not_gt hu)
  rw [e,zero_mul]
  have z (a : H → Core k) : avg (fun y : Strip H => (front k x hx a y).bound v) = 0 := by
    unfold front
    rw [←tie (routeOf k) v a x hx,valueScale]
    exact mul_eq_zero_of_left e _
  simp_rw [z]
  simp [avg]

def through (a : H → Ticket) :=
  let z := drawAll k H a
  ((front k x hx z.1 z.2.1).amount (fun _ => 0) z.2.2.2)
theorem innerCost (hq : 0 < Fintype.card H) (e : (H → Ticket) → ℚ) (he : ∀ j, 0 ≤ e j)
    (a : H → Core k) (y : Strip H) (d : H → Event.Other k) :
    let t := fun c => (drawAll k H).symm (a,y,d,c)
    avg (fun c => Moment.fee Moment.width (e (t c) + through k x hx (t c))) ≤
    avg (fun c => e (t c)) + totalFront k x hx a y := by
  intro t
  have z := (front k x hx a y).averaged hq (fun c => e (t c)) (fun c => he (t c))
  rw [guardMean,guardMean] at z
  have eq (c : H → Column) : e (t c) + through k x hx (t c) =
      (front k x hx a y).amount (fun z => e (t z)) c := by
    have s : drawAll k H (t c) = (a,y,d,c) := (drawAll k H).apply_symm_apply _
    unfold through
    rw [s]
    unfold Prefix.amount
    rw [zero_add]
  simp_rw [eq]
  exact z
#print axioms wholeFront
#print axioms innerCost
end
end Short2755.Primary.RootGame.Alias29.Reentry
