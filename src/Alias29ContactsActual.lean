import Alias29ContactsNormalized
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000
section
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

section
variable {H : Type} [Fintype H] [DecidableEq H] (k : Fin 3)
  (x : Word44 → ℚ) (hx : ∀ v, 0 ≤ x v)
theorem bundle (hq : 0 < Fintype.card H) (e : (H → Ticket) → ℚ) (he : ∀ j, 0 ≤ e j) :
    avg (fun a => Moment.fee Moment.width (e a + through k x hx a)) ≤
    avg e + avg (fun a : H → Core k => avg (totalFront k x hx a)) := by
  let : Nonempty (H → Event.Other k) := ⟨fun _ => ⟨0,by positivity⟩⟩
  rw [decompose k H _,decompose k H e,←avgPlus]
  apply avgMono
  intro a
  rw [←avgPlus]
  apply avgMono
  intro y
  rw [←avgConst (A:=H → Event.Other k) (totalFront k x hx a y),←avgPlus]
  exact avgMono (innerCost k x hx hq e he a y)
theorem ticketCharge (hq : 0 < Fintype.card H) (cap : Fintype.card H ≤ 28)
    (e : (H → Ticket) → ℚ) (he : ∀ j, 0 ≤ e j)
    {c : ℚ} (hc : 0 < c) (small : ∀ v, x v ≤ c)
    (off : ∀ v, Event.width k ≤ v.1.val → x v = 0)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (price : ∀ b < 11, Step H (Event.width k) b (F b) (F (b+1)))
    (last : ∀ s i, i ≤ 65 → endPrice (Fintype.card H) c s i / c ≤ F 11 s i) :
    avg (fun a => Moment.fee Moment.width (e a + through k x hx a)) ≤
    avg e + (∑ v, x v) * (ownerNumerator (Event.width k) (Fintype.card H) (F 0) /
      (Event.width k:ℚ)^Fintype.card H) :=
  (bundle k x hx hq e he).trans (add_le_add le_rfl (wholeFront k x hx cap hc small off nz price last))
#print axioms ticketCharge
end

variable {H : Type} [Fintype H] [DecidableEq H] (k : Fin 3)
def coreWord (z : Core k) : Word44 := ((routeOf k z).site 0,z.2)
def ordinaryEvent (a : H → Ticket) (r : Ticket) :=
  (∀ t < 44, Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t) ∧
  Guard (Event.terminal k ∘ a) (Event.terminal k r)

variable (a : H → Ticket)
def helpers := paths (routeOf k ∘ (drawAll k H a).1)
def keys := stripDigits (drawAll k H a).2.1

omit [Fintype H] [DecidableEq H] in
theorem ordinarySame (r : Ticket) (t : ℕ) (ht : t < 44) :
    Direct (helpers k a) (fromRoute (coreWord k (draw k r).1))
      (keys k a) (Paths.ordinary (draw k r).2.1) t ↔
    Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t := by
  have h (j : H) (t : ℕ) (l : t ≤ 44) :
      (helpers k a).pos j t = (Event.tapes k a).pos j t := drawSite k (a j) t l
  have d (j : H) : (helpers k a).dir j t = (Event.tapes k a).dir j t := sameDir k (a j) t ht
  have e : Sibling (fromRoute (coreWord k (draw k r).1)) t = Sibling (Event.path k r) t := by
    change Sibling (routeOf k (draw k r).1) t = _
    rw [Sibling,Sibling,drawSite k r t ht.le,sameDir k r t ht]
    rfl
  simp only [Direct,Visited,GoodSend,h _ _ ht.le,h _ _ ht,d,e]
  rfl

omit [DecidableEq H] in
theorem eventSame (r : Ticket) :
    ordinaryEvent k a r ↔
      (draw k r).2.1 ∈ good (helpers k a) (keys k a) (coreWord k (draw k r).1) ∧
      Guard (Event.terminal k ∘ a)
        (realize ((routeOf k (draw k r).1).site 44) (draw k r).2.2.1) := by
  rw [ordinaryEvent,sameEnd,passes]
  exact and_congr (forall_congr' (fun t => forall_congr' (ordinarySame k a r t) |>.symm)) Iff.rfl

def observed (v : Word44) :=
  (guardData (routeOf k ∘ (drawAll k H a).1)).g v (drawAll k H a).2.2.2
theorem guardObserved (z : Core k) :
    observed k a (coreWord k z) = avg (fun c => Masks.ind
      (Guard (Event.terminal k ∘ a) (realize ((routeOf k z).site 44) c))) := by
  have e : (fun h => decode h (couple ((fun j => ((routeOf k ∘ (drawAll k H a).1) j).site 44),
      (drawAll k H a).2.2.2) h)) = Event.terminal k ∘ a := by
    funext h
    exact sameEnd k (a h)
  unfold observed
  simp only [guardData,PhysicalRanks.fraction,Masks.pass,e,avg,cardColumn,sum_div,PhysicalRanks.uniform,Nat.cast_ofNat]
  apply sum_congr rfl
  intro c _
  rw [one_div,div_eq_mul_inv,mul_comm]
  rfl
#print axioms eventSame
#print axioms guardObserved
end
end Short2755.Primary.RootGame.Alias29.Reentry
