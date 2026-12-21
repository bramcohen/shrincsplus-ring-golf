import Uniform2754IncompleteSideFlagRun
import Uniform2754IncompleteSideFlagEdge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
namespace FlagWeights
open _root_.Uniform2754.SideEval.Wide

variable {s : Four.Spec} {gap y : ℕ} {D : Cover.Band Spot} {flip : Bool}
    {f : Flags → ℚ}

def boundaryValue (R : s.Run gap) (y : ℕ) (flip : Bool) (f : Flags → ℚ) (a : Flags) :=
  if (false,flip) ∈ a then 0 else
    evalAt marks (fraction R.boundary y 0 flip) f (insert (false,flip) a)

def combined (R : s.Run gap) (y : ℕ) (flip : Bool) (f : Flags → ℚ) (a : Flags) :=
  evalAt marks (fraction R.plain y 0 flip) f a + boundaryValue R y flip f a

theorem evalNN (hf : ∀ a, 0 ≤ f a) (v y b : ℕ) (flip : Bool) (a : Flags) :
    0 ≤ evalAt marks (fraction v y b flip) f a :=
  sum_nonneg fun i _ => mul_nonneg (by unfold fraction; positivity) (extendNN hf _ _)

theorem combinedNN (R : s.Run gap) (hf : ∀ a, 0 ≤ f a) (y : ℕ) (flip : Bool) (a : Flags) :
    0 ≤ combined R y flip f a := by
  refine add_nonneg (evalNN hf _ _ _ _ _) ?_
  unfold boundaryValue
  split
  · exact le_rfl
  exact evalNN hf _ _ _ _ _

theorem boundarySum (R : s.Run gap) (g : s.Valid) (last : 1024 ≤ s.last)
    (y : ℕ) (flip : Bool) (f : Flags → ℚ) (a : Flags) :
    boundaryValue R y flip f a =
      ∑ j ∈ range (10-s.age), if (false,flip) ∈ a then 0 else
        evalAt marks (fraction (s.sourceAt gap j) y 0 flip) f (insert (false,flip) a) := by
  by_cases h : (false,flip) ∈ a
  · simp [boundaryValue,h]
  simp only [boundaryValue,h,if_false,evalAt,fraction,R.boundaryDigit g last,
    Nat.cast_sum,sum_div,sum_mul]
  rw [sum_comm]

variable (R : s.Run gap) (h : Grid s D (address flip) gap y flip
  (mainPrice s y flip) (aliasPrice s y flip)) (hf : ∀ a, 0 ≤ f a)

theorem headPrice (a : Flags) :
    priceAtState D (slotsHere 1 11) gap y f ((h.sweep.project f hf).edge (address flip)) 0 0 a ≤
      evalAt marks (fraction R.plain y 0 flip) f a := by
  have le := (h.sweep.project f hf).valueBound h.ends (h.sweep.terminal f hf)
    (Nat.zero_le _) (a := 0) (fun _ _ => by simp [Lane.floorAt]) a
  rw [R.start]
  simp only [Projection.value,Sweep.project,Grid.sweep,evalAt,fraction,Nat.sub_zero,
    one_mul,div_eq_mul_inv,mul_assoc] at le ⊢
  exact le

theorem firstPrice {z : Spot} (hz : z ∈ slotsHere 1 11) (cap : D.right z ≤ y)
    (right : intervals.right (orient flip z) = D.right z)
    (live : firstMark s z ≠ 0) (a : Flags) :
    h.sweep.source hf (firstMark s) 0 z a ≤
      if (false,flip) ∈ a then 0 else
        evalAt marks (fraction (s.sourceAt gap (9-z.1)) y 0 flip) f (insert (false,flip) a) := by
  have g := h.valid
  have small : intervals.right (orient flip z) < 2048 := by
    rw [right]
    exact cap.trans_lt (by have := h.small; have last : s.last < 2048 := g.grid.last; omega)
  obtain ⟨_,age,_,tag⟩ := firstShape hz small live
  obtain ⟨_,addr,rate⟩ := sourceShape hz small live
  have ht := (h.ends.aligned z hz cap).2
  have pos : 0 < address flip z := by rw [addr]; positivity
  have hi : address flip z ≤ y := by omega
  unfold Sweep.source
  rw [tag]
  split
  · exact le_rfl
  rw [rate,evalAt,Projection.value,mul_sum]
  refine sum_le_sum fun i hi' => ?_
  let v := (s.lane gap y 0).vector (address flip z) (gap+1)
  have lim := hi.trans h.small
  have pass := Lane.rowReady (Four.Spec.laneValid g h.small gap 0) lim
    (Lane.passAt h.success lim)
  have le := Four.Spec.sourcePays g pos hi h.small (indexLt flip i)
    (v := v) (pass.fits _)
  have same : s.sourceAt gap (9-z.1) = s.source (address flip z) v := by
    rw [Four.Spec.sourceAt,show 9-z.1+1 = 10-z.1 by omega,←addr]
    rfl
  rw [same,fraction,Nat.sub_zero,Int.toNat_zero,Nat.zero_add]
  change s.sourcePrice (address flip z) *
    ((digit 128 ((y-address flip z)*4+idx flip i) v : ℚ) *
      ((1/2^76:ℚ) * extend f (insert (false,flip) a) i)) ≤ _
  rw [←mul_assoc,←mul_assoc,one_div,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (by positivity))
    (extendNN hf _ _)

theorem totalPrice (last : 1024 ≤ s.last)
    (right : ∀ z ∈ slotsHere 1 11, intervals.right (orient flip z) = D.right z) (a : Flags) :
    priceAtState D (slotsHere 1 11) gap y f
      (Boundary.augment D ((h.sweep.project f hf).edge (address flip))
        (h.sweep.source hf (firstMark s))) 0 0 a ≤ combined R y flip f a := by
  unfold combined
  refine (Boundary.root a).trans (add_le_add (headPrice R h hf a) ?_)
  rw [boundarySum R h.valid last]
  let S := (outgoing D (slotsHere 1 11) gap y 0).filter (fun z => D.left z = 0)
  let U := S.filter (fun z => firstMark s z ≠ 0)
  let fee := fun z => h.sweep.source hf (firstMark s) 0 z a
  let unit := fun j => if (false,flip) ∈ a then 0 else
    evalAt marks (fraction (s.sourceAt gap j) y 0 flip) f (insert (false,flip) a)
  let index := fun z : Spot => 9-z.1
  have sub (z) (hz : z ∈ U) :
      index z ∈ range (10-s.age) ∧ address flip z = 2^(index z+1) ∧ fee z ≤ unit (index z) := by
    obtain ⟨mem,live⟩ := mem_filter.mp hz
    obtain ⟨tile,⟨⟨_,cap⟩,_⟩⟩ := mem_filter.mp (mem_filter.mp mem).1
    change D.right z ≤ (y:ℤ) at cap
    have lt : intervals.right (orient flip z) < 2048 := by
      rw [right z tile]
      have := h.small
      have sm : s.last < 2048 := h.valid.grid.last
      omega
    obtain ⟨age,lo,_⟩ := firstShape tile lt live
    refine ⟨mem_range.mpr (by unfold index; omega),?_,
      firstPrice h hf tile cap (right z tile) live a⟩
    rw [(sourceShape tile lt live).2.1,show index z+1 = 10-z.1 by unfold index; omega]
  have inj : Set.InjOn index U := by
    intro u hu v hv eq
    obtain ⟨mu,⟨⟨_,cu⟩,_⟩⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1
    obtain ⟨mv,⟨⟨_,cv⟩,_⟩⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1
    apply h.ends.unique _ mu cu _ mv cv
    rw [(sub u hu).2.1,(sub v hv).2.1,eq]
  have same : (∑ z ∈ S, fee z) = ∑ z ∈ U, fee z := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro z hz no
    have zero : firstMark s z = 0 := by simpa [hz] using no
    simp [fee,Sweep.source,zero]
  change (∑ z ∈ S, fee z) ≤ ∑ j ∈ range (10-s.age), unit j
  rw [same]
  refine (sum_le_sum fun z hz => (sub z hz).2.2).trans ?_
  rw [←sum_image inj]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact (sub z hz).1
  intro j _ _
  unfold unit
  split
  · exact le_rfl
  exact evalNN hf _ _ _ _ _

#print axioms totalPrice
#print axioms firstPrice
#print axioms headPrice
end FlagWeights
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
