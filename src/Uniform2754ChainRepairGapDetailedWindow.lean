import Uniform2754ChainRepairGapPartialFactor
import Alias29ContactsPairCarry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
section
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u : ℕ} {g : Fin n → Status}
def innerMenu (b : Fin 11) (c u k : ℕ) (f : Bits 4) (d m : Mask) (V : ℕ → ℚ) (p : Pick (Fin n)) :=
  avg fun a : Fin (radix b.val) => ∑ x : Masks.Mask,
    orientation (fixedMask c d) x * ((1 / discount m) *
      V (k + load p false + load p true) *
      tallyProduct u b.val n k (load p) m f c (fun r => stripAt b c r a x))

theorem digitMatrix (b : Fin 11) (c u : ℕ) (f : Bits 4) (d m : Mask) (V : ℕ → ℚ)
    (h : Restrict b.val g) :
    (∑ l : Labeling m (Fin n),∑ x : Choices g u b.val f (role l),
      maskFee b c u g (picked x) * digitCost b c d (picked x) *
      V (activeChoices (picked x)).card) =
    ∑ p : Pick (Fin n), weight g u b.val p *
      innerMenu b c u (atAge b.val g 0).card f d m V p := by
  let F (a : Fin (radix b.val)) (x : Masks.Mask) (l : Labeling m (Fin n))
      (i : Choices g u b.val f (role l)) :=
    maskFee b c u g (picked i) * V (activeChoices (picked i)).card *
      ∏ j,stripAt b c (picked i j) a x
  refine Eq.trans (b:= avg (fun a : Fin (radix b.val) => ∑ x : Masks.Mask,
    orientation (fixedMask c d) x * ∑ l,∑ i,F a x l i)) ?_ ?_
  · unfold avg
    simp only [mul_sum]
    conv_rhs => arg 1; arg 2;ext a;rw [sum_comm]
    conv_rhs => arg 1;rw [sum_comm]
    rw [sum_div]
    refine sum_congr rfl fun l _ => ?_
    conv_rhs => arg 1;arg 2;ext a;rw [sum_comm]
    conv_rhs => arg 1;rw [sum_comm]
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold digitCost avg
    rw [←mul_div_assoc,div_mul_eq_mul_div]
    refine congrArg (· / _) ?_
    simp only [mul_sum,sum_mul]
    exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by unfold F;ring
  unfold F
  have h0 (a x) := branchFactor b c u f g m V (fun r => stripAt b c r a x) h
  simp_rw [h0]
  unfold innerMenu avg
  simp only [mul_sum,←mul_div_assoc]
  rw [←sum_div]
  conv_lhs => arg 1;arg 2;ext a;rw [sum_comm]
  conv_lhs => arg 1;rw [sum_comm]
  refine congrArg (· / _) ?_
  exact sum_congr rfl fun p _ => sum_congr rfl fun a _ => sum_congr rfl fun x _ => by ring
#print axioms digitMatrix
end Single
end

section
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n : ℕ} {g : Fin n → Status}

def compressed (b : Fin 11) (c u : ℕ) (f : Bits 4) (V : (Fin n → Status) → ℕ → ℚ)
    (e : Bool) (g : Fin n → Status) :=
  ∑ p : Pick (Fin n), weight g u b.val p *
    ∑ d : Mask,Masks.ind (fits c d) *
      innerMenu b c u (atAge b.val g 0).card f d (needMask e d) (V g) p

theorem compressShort (b : Fin 11) (c u : ℕ) (f : Bits 4) (V : (Fin n → Status) → ℕ → ℚ)
    (e : Bool) (h : Limit4 b.val g) :
    menuFee b c u f V e g = compressed b c u f V e g := by
  rw [withoutRanks,compressed,Fintype.sum_sigma]
  simp only [Fintype.sum_sigma,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  have t := congrArg (fun v => Masks.ind (fits c d)*v)
    (digitMatrix b c u f d (needMask e d) (V g) h.1)
  simp only [mul_sum] at t
  refine t.trans ?_
  exact sum_congr rfl fun _ _ => mul_left_comm ..

open Cut
theorem compressedCost {k : Fin 3} {b : Fin 11} {c : ℕ} {P : Occurrence}
    {V : (Fin n → Status) → ℕ → ℚ}
    (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (nn : ∀ g h,0 ≤ V g h) (pay : Paid k n b c P V)
    (Q : Quotes (Fin n))
    (last : ∀ i j g,Limit4 b.val g →
      avg (fun f => compressed b c (Event.width k) (stencil b.val f) V i g) ≤ Q b.val i j g)
    (step : ∀ a,a<b.val → ∀ i j g, Limit4 a g →
      avg (fun f => linear (Event.width k) a f mark4 (Q (a+1)) i j g) ≤ Q a i j g) :
    occurrenceCost P k n ≤ Load.unitCap k * normalized (Event.width k) false Q := by
  refine finiteCost hn hc hp nn pay Q ?_ step
  intro i j g p
  simp_rw [fun f => compressShort b c (Event.width k) (stencil b.val f) V i p]
  exact last i j g p
#print axioms compressedCost
end Single
end

namespace Single
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {r : H → Choice} {w : Window} {m : Mask}

def projectedWindow (w : Window) (n a i : ℕ) (m : Mask) : Window :=
  let rem := min w.y (n-w.x-a)
  ⟨i,a-i,w.x,rem,if m.Nonempty then 2 else 0,w.tx,if rem=0 then 0 else w.ty⟩
def badgeFits (x t : ℕ) := (t=0 ∨ t=2) ∧ (x=0 → t=0)

structure Describes (b : ℕ) (g : H → Status) (w : Window) : Prop where
  reach : Limit4 b g
  k : (atAge b g 0).card = w.k
  x : (atAge b g 1).card = w.x
  y : (atAge b g 2).card = w.y
  z : (atAge b g 3).card ≤ w.z
  tx : coveredBy b g 1 w.tx
  ty : coveredBy b g 2 w.ty
  tz : coveredBy b g 3 w.tz
  capX : badgeFits w.x w.tx
  capY : badgeFits w.y w.ty
  capZ : badgeFits w.z w.tz
  size : w.k+w.x+w.y+w.z ≤ Fintype.card H

abbrev updated (b : ℕ) (g : H → Status) (r : H → Choice) := afterwards b g mark4 r
variable (f : Flow b u g r)
include f
theorem sameAge (j : H) : ageAt (b+1) (updated b g r j) = ageAt (b+1) (later b g r j) := by
  rw [f.age]; exact newAge (f.prior.1 j) (f.idle j) _
theorem updatedAge (i : ℕ) : atAge (b+1) (updated b g r) i = atAge (b+1) (later b g r) i := by
  ext j
  simp only [atAge,mem_filter,sameAge f]
theorem untouchedTag {a t : ℕ} (l : 0<a) (h : a<3) (p : coveredBy b g a t) :
    coveredBy (b+1) (updated b g r) (a+1) t := by
  intro j v
  rw [sameAge f] at v
  obtain ⟨s,d⟩ := (f.shift j a l h).mp v
  simp only [updated,afterwards,Status.after,d,if_true]
  exact p j s
theorem freshBadge (h : has r 4 ↔ m.Nonempty) :
    coveredBy (b+1) (updated b g r) 1 (if m.Nonempty then 2 else 0) := by
  intro j v
  rw [sameAge f] at v
  obtain ⟨s,d⟩ := (f.recent j).mp v
  simp only [updated,afterwards,Status.after,s,d,Bool.false_eq_true,if_false,badge]
  by_cases q : four r j
  · rw [if_pos (h.mp ⟨j,q.1⟩)]
    simp [premium,mark4,q,q.1,budget]
  simp [premium,mark4,q,budget];split_ifs <;> omega

theorem shiftWindow (h : has r 4 ↔ m.Nonempty) (t : Describes b g w) :
    Describes (b+1) (updated b g r)
      (projectedWindow w (Fintype.card H) (engaged r).card (stays r) m) := by
  let A := atAge (b+1) (later b g r) 3
  have sub : A ⊆ atAge b g 2 := by
    intro j v
    exact mem_filter.mpr ⟨mem_univ _,((f.shift j 2 (by decide) (by decide)).mp (mem_filter.mp v).2).1⟩
  have r0 := card_le_card sub
  have q : (engaged r).card + (atAge b g 1).card ≤ Fintype.card H := by
    have z := card_le_univ (atAge b g 1 ∪ engaged r)
    rw [card_union_of_disjoint (disjointOne f.paid)] at z;omega
  have p := f.released
  have v := t.x
  have s := t.y
  let rem := min w.y (Fintype.card H-w.x-(engaged r).card)
  have z : A.card ≤ rem := by
    have k : A.card ≤ Fintype.card H - (atAge b g 1).card - (engaged r).card := f.remain
    unfold rem;omega
  unfold projectedWindow
  refine ⟨keep4 t.reach f.unique f.idle,?_,?_,?_,?_,freshBadge f h,
    untouchedTag f (by decide) (by decide) t.tx,?_,?_,t.capX,?_,?_⟩
  · rw [updatedAge f];exact f.live
  · rw [updatedAge f];dsimp;omega
  · rw [updatedAge f,f.carry];exact t.x
  · rw [updatedAge f];exact z
  · change coveredBy _ _ _ (if rem=0 then 0 else w.ty)
    split
    · intro j lj
      rw [sameAge f] at lj
      have c : 0<A.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,lj⟩⟩
      omega
    exact untouchedTag f (by decide) (by decide) t.ty
  · unfold badgeFits
    dsimp
    split
    · rename_i a
      refine ⟨Or.inr rfl,fun e => ?_⟩
      have y := f.zeroTag h (by omega)
      simp [tagOf,a] at y
    simp
  · have k := t.capY.1
    unfold badgeFits;dsimp;split_ifs <;> omega
  dsimp;omega
#print axioms shiftWindow
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
