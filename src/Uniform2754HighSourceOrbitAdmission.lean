import Uniform2754HighSourceOrbitPermit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 3000000
set_option maxRecDepth 19000
section
variable {n m : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
abbrev Seat (k : Fin 3) (y : Ticket) (n m : ℕ) :=
  Finset (Fin n) → Fin m.factorial → {v : Slot // siteEligible k y v}

def occupied (p : Ticket → Path) (c : ℕ) (v : Permit k y n m)
    (a : Seat k y n m) (b : Bucket n) (z : Ticket) :=
  Masks.ind ((survivors (survivor k y) b).card=c) *
    ∑ T ∈ ((survivors (survivor k y) b)ᶜ).powersetCard m,
      ∑ l : Fin m.factorial,Masks.ind (¬Twin.centered p (Event.path k y) z ∧
        (p z).site (a T l).val.t=(a T l).val.u) *
          ∏ j ∈ T,Masks.ind ((v.plan T l j).hit k (b j))

theorem indPos (P : Prop) : 0≤Masks.ind P := by unfold Masks.ind;split <;> norm_num
private theorem collectAvg {X A : Type} [Fintype X] (S : Finset A) (f : X → A → ℚ) :
    avg (fun z => ∑ a ∈ S,f z a)=∑ a ∈ S,avg (fun z => f z a) := by
  unfold avg
  rw [sum_comm,sum_div]

theorem occupiedBound (p : Ticket → Path) (h : Seeded p (Event.path k y) (i+1))
    (c : ℕ) (v : Permit k y n m) (a : Seat k y n m) (b : Bucket n) :
    avg (fun z => occupied k y p c v a b z) ≤
      ((1-chance (i+1))*(2/2048))*routeCost k y c m v.plan b := by
  unfold occupied routeCost
  rw [avgMultiple,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (indPos _)
  rw [collectAvg,mul_sum]
  apply sum_le_sum
  intro T _
  rw [collectAvg,mul_sum]
  apply sum_le_sum
  intro l _
  obtain ⟨lo,hi,tg⟩ := (a T l).property
  have q := carrierMass h (a T l).val lo hi tg
  have e {X : Type} [Fintype X] (f : X → ℚ) (r : ℚ) :
      avg (fun z => f z*r)=avg f*r := by
    unfold avg
    rw [←sum_mul,div_mul_eq_mul_div]
  rw [e]
  exact mul_le_mul_of_nonneg_right q (prod_nonneg fun _ _ => indPos _)
#print axioms occupiedBound
end

variable {n m : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
structure Allocation (n m : ℕ) extends Stages k y n m where
  seat : Fin m → Seat k y n (m-1)

def admission (p : Ticket → Path) (c : ℕ) (v : Allocation k y n m) (b : Bucket n) (z : Ticket) :=
   ((Masks.ind (0<c)*routeCost k y (c-1) m v.same.plan b)*Masks.ind (Twin.centered p (Event.path k y) z)) +
   (routeCost k y c m v.absent.plan b*Masks.ind (¬Twin.centered p (Event.path k y) z) +
    ∑ j,occupied k y p c (v.used j) (v.seat j) b z)

theorem admissionBound (p : Ticket → Path) (h : Seeded p (Event.path k y) (i+1))
    (c : ℕ) (v : Allocation k y n m) (b : Bucket n) :
    avg (admission k y p c v b) ≤ stageCost k i y c v.toStages b := by
  unfold admission stageCost
  rw [avgPlus,avgMultiple,centerMass h,avgPlus,avgMultiple,otherMass h,avgSeries,mul_sum]
  apply add_le_add
  · exact le_of_eq (by ring)
  apply add_le_add
  · exact le_of_eq (mul_comm _ _)
  exact sum_le_sum fun j _ => occupiedBound k i y p h c (v.used j) (v.seat j) b

def chosen (z : Ticket) (t : Fin 46) (out : Option Bool) :=
  match out with
  | none => z
  | some d => Twin.force t d z

theorem funded (p : Ticket → Path) (h : Seeded p (Event.path k y) (i+1))
    (c : ℕ) (v : Allocation k y n m) (b : Bucket n) (f : Ticket → ℚ)
    (t : Fin 46) (out : Option Bool) (w : ℚ) (hw : 0≤w)
    (nn : ∀ z,0≤f z)
    (cover : ∀ z,f z ≤ w * admission k y p c v b z) :
    avg (fun z => f (chosen z t out)) ≤ 2 * (w * stageCost k i y c v.toStages b) := by
  have a := avgMono cover
  rw [avgMultiple] at a
  have q := a.trans (mul_le_mul_of_nonneg_left (admissionBound k i y p h c v b) hw)
  apply le_trans _ (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℚ)≤2))
  cases out with
  | some d => exact forceUpper t d f nn
  | none =>
    have d : 0≤avg f := div_nonneg (sum_nonneg fun z _ => nn z) (by positivity)
    change avg f ≤ 2 * avg f
    linarith only [d]
#print axioms funded
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
