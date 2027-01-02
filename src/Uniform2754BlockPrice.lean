import Uniform2754BlockLiftPolynomial
import Uniform2754BlockPilot
namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
open scoped Classical
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.BlockCut
open Short2755.Primary.RootGame.Alias29.Paths
open _root_.Uniform2754.Block (Rank)
open Polynomial (C)
set_option exponentiation.threshold 3000
set_option linter.unusedSectionVars false
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
section
section
abbrev directionEnd := _root_.Uniform2754.Block.depart
theorem direction_count : ∀ i : Fin 4,
    (univ.filter (fun b : Fin 16 => directionEnd b < i.val)).card = 16 - (16 >>> i.val) := by
  decide +kernel

abbrev Middle := Fin 16 × Rank
def middleEnd (v : Middle) := directionEnd v.1
def middleTags (v : Middle) : Ranks := vec 2 v.2
def earlyCount (i : Fin 4) := (16 - (16 >>> i.val)) * 1445
theorem middleEarly {R : Type} [CommSemiring R] (i : Fin 4) :
    early middleEnd (fun _ => (1:R)) i = (earlyCount i : R) := by
  rw [early,Fintype.sum_prod_type]
  have eq (b : Fin 16) : (∑ z : Rank, if middleEnd (b,z) < i.val then (1:R) else 0) =
      if directionEnd b < i.val then (1445:R) else 0 := by
    by_cases h : directionEnd b < i.val <;> simp [middleEnd,h,Rank]
  simp_rw [eq]
  rw [←sum_filter,sum_const,direction_count,nsmul_eq_mul]
  simp [earlyCount]

theorem early_numbers : earlyCount 0 = 0 ∧ earlyCount 1 = 11560 ∧
    earlyCount 2 = 17340 ∧ earlyCount 3 = 20230 := by decide
#print axioms middleEarly

end

section
variable {R J T : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (k : ℕ) (A : Finset (Fin 4)) (z : R) (t : Finset T)
    (aim : T → Rank) (new : T → J → Run) (newTag : T → J → Ranks) (u : T → R)

def middleSurviving (r : Fin 4) (v : Rank) :=
  mass (atFirst middleEnd r) (one middleEnd middleTags (vec 2 v) A z (fun _ => 1)) true

def lowRow (r : Fin 4) (c : ℕ) :=
  ∑ y ∈ t, middleSurviving A z r (aim y) ^ c *
    rest (new y) (newTag y) (vec 2 (aim y)) A z (u y)
def fullRow :=
  ∑ y ∈ t, ∑ x : Fin k → Middle, testRow middleEnd middleTags x (new y) (newTag y)
    (vec 2 (aim y)) A z (fun _ => 1) (u y)

theorem aggregate (ne : A.Nonempty) (h : ∀ y ∈ t, ∀ j, activation (new y j)) :
    fullRow k A z t aim new newTag u =
      lift 8 k (Fintype.card J) (earlyCount (A.min' ne) : R)
        (lowRow A z t aim new newTag u (A.min' ne)) := by
  unfold fullRow
  let r := A.min' ne
  let b := fun y => middleSurviving A z r (aim y)
  let m := fun y => rest (new y) (newTag y) (vec 2 (aim y)) A z (u y)
  refine Eq.trans ?_ (summed t 8 k (Fintype.card J) (earlyCount r : R) b m)
  apply sum_congr rfl
  intro y hy
  rw [run_lift _ _ _ _ _ _ _ _ _ _ (h y hy) ne,Fintype.card_fin,middleEarly]
  rfl
theorem small_pairs :
    (∑ d ∈ range 6, min (12+1) (8-d)) = 33 ∧
    (∑ d ∈ range 6, ∑ m ∈ range (d+1), min (m+1) 2 * min (12+1) (8-d)) = 163 := by
  decide +kernel
#print axioms aggregate
#print axioms small_pairs

end

variable {R J T : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (k : ℕ) (A : Finset (Fin 4)) (z : R) (t : Finset T)
    (aim : T → Rank) (new : T → J → Run) (newTag : T → J → Ranks) (u : T → R)


open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Short2755.Primary.RootGame.Alias29.Contacts.Masks (ind)

def tableRow : R :=
  if ne : A.Nonempty then
    lift 8 k (Fintype.card J) (earlyCount (A.min' ne) : R)
      (lowRow A z t aim new newTag u (A.min' ne))
  else
    (∑ v : Middle, z ^ ((Run.initial (middleEnd v)).atom 2).stay) ^ k *
      ∑ y ∈ t, u y * z ^ survivors (new y)

theorem table_ok (h : ∀ y ∈ t, ∀ j, activation (new y j)) :
    tableRow k A z t aim new newTag u = fullRow k A z t aim new newTag u := by
  unfold tableRow
  split
  · rename_i ne
    exact (aggregate _ _ _ _ _ _ _ _ ne h).symm
  · rename_i e
    rw [not_nonempty_iff_eq_empty.mp e,fullRow,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [unconditioned]
    simp only [Fintype.card_fin,one_mul]

variable (fee : T → ℚ) (s : ℕ) (M : WordMask)
def entry : ℚ :=
  difference (fun B => (tableRow k B (Polynomial.X : Polynomial ℚ) t aim new newTag
    (fun y => C (fee y))).coeff s) M

theorem table_exact (h : ∀ y ∈ t, ∀ j, activation (new y j)) :
    entry k t aim new newTag fee s M =
      ∑ y ∈ t, ∑ x : Fin k → Middle,
        fee y * ind (survivors (runs middleEnd x (new y)) = s) *
        ind (unearned middleEnd middleTags x (new y) (newTag y) (vec 2 (aim y)) = M) := by
  have split (B : WordMask) : tableRow k B (Polynomial.X : Polynomial ℚ) t aim new newTag
      (fun y => C (fee y)) = ∑ y ∈ t, ∑ x : Fin k → Middle,
        polyRow middleEnd middleTags x (new y) (newTag y) (vec 2 (aim y)) B
          (fun _ => 1) (fee y) := by
    rw [table_ok _ _ _ _ _ _ _ _ h]
    simp only [fullRow,polyRow,map_one]
  unfold entry difference
  simp_rw [split]
  simp only [Polynomial.finsetSum_coeff,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have e := exact_mask middleEnd middleTags (new y) (newTag y) (vec 2 (aim y))
    (fun _ => 1) (fee y) s (Fin k) M
  simpa only [difference,Polynomial.finsetSum_coeff,mul_sum,survivorsAt,prod_const_one,
    one_mul] using e

theorem entry_nonneg (h : ∀ y ∈ t, ∀ j, activation (new y j))
    (nn : ∀ y ∈ t, 0 ≤ fee y) : 0 ≤ entry k t aim new newTag fee s M := by
  rw [table_exact _ _ _ _ _ _ _ _ h]
  have pos (P : Prop) : 0 ≤ ind P := by unfold ind;split <;> simp
  exact sum_nonneg fun y my => sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (nn y my) (pos _)) (pos _)
#print axioms table_exact
#print axioms entry_nonneg

end

section
variable {R J T : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (k : ℕ) (A : Finset (Fin 4)) (z : R) (t : Finset T)
    (aim : T → Rank) (new : T → J → Run) (newTag : T → J → Ranks) (u : T → R)


open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Short2755.Primary.RootGame.Alias29.Contacts.Masks (ind)

def missed (x : Fin k → Middle) (y : T) : WordMask :=
    univ.filter fun i => ¬exactAt (runs middleEnd x (new y)) (ranks middleTags x (newTag y))
      (vec 2 (aim y)) i
def granted (x : Fin k → Middle) (y : T) :=
    unearned middleEnd middleTags x (new y) (newTag y) (vec 2 (aim y))

theorem granted_subset (x : Fin k → Middle) (y : T) :
    granted k aim new newTag x y ⊆ missed k aim new newTag x y := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hi).2 (Or.inl e)⟩

theorem below_equal (x : Fin k → Middle) (y : T) (h : ∀ j, activation (new y j))
    (lt : k+Fintype.card J < 8) :
    granted k aim new newTag x y = missed k aim new newTag x y := by
  apply Subset.antisymm (granted_subset ..)
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rintro (a | b)
  · exact (mem_filter.mp hi).2 a
  · obtain ⟨p,q⟩ := counts middleEnd x (new y) h i
    rw [p,q] at b
    have le := card_le_univ (following (atFirst middleEnd i) x)
    rw [Fintype.card_fin] at le
    omega

variable (fee : T → ℚ) (s : ℕ) (M : WordMask)
def originalEntry :=
  ∑ y ∈ t, ∑ x : Fin k → Middle, fee y *
    ind (survivors (runs middleEnd x (new y)) = s) * ind (missed k aim new newTag x y = M)
theorem below_exact (h : ∀ y ∈ t, ∀ j, activation (new y j)) (lt : k+Fintype.card J < 8) :
    entry k t aim new newTag fee s M = originalEntry k t aim new newTag fee s M := by
  rw [table_exact _ _ _ _ _ _ _ _ h,originalEntry]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro x _
  rw [←below_equal k aim new newTag x y (h y hy) lt]
  rfl

theorem direct_ge (h : ∀ y ∈ t, ∀ j, activation (new y j)) (nn : ∀ y ∈ t, 0 ≤ fee y) :
    originalEntry k t aim new newTag fee s ∅ ≤ entry k t aim new newTag fee s ∅ := by
  rw [table_exact _ _ _ _ _ _ _ _ h,originalEntry]
  apply sum_le_sum
  intro y hy
  apply sum_le_sum
  intro x _
  have pos (P : Prop) : 0 ≤ ind P := by unfold ind;split <;> simp
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (nn y hy) (pos _))
  by_cases e : missed k aim new newTag x y = ∅
  · have a := granted_subset k aim new newTag x y
    rw [e,subset_empty] at a
    unfold granted at a
    rw [e,a]
  rw [show ind (missed k aim new newTag x y = ∅) = 0 by simp [ind,e]]
  exact pos _
#print axioms direct_ge
#print axioms below_exact

end

variable {R J T : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (k : ℕ) (A : Finset (Fin 4)) (z : R) (t : Finset T)
    (aim : T → Rank) (new : T → J → Run) (newTag : T → J → Ranks) (u : T → R)


open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Short2755.Primary.RootGame.Alias29.Contacts.Masks (ind)

def supersets (B : WordMask) : Finset WordMask := univ.filter fun D => B ⊆ D
theorem inhabitedAbove (B : WordMask) : (supersets B).Nonempty :=
  ⟨B,mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩⟩

def price (f : WordMask → ℚ) (B : WordMask) : ℚ :=
  (supersets B).sup' (inhabitedAbove B) f

theorem safe (f : WordMask → ℚ) {B D : WordMask} (h : B ⊆ D) :
    f D ≤ price f B := le_sup' f (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem cheapest (f : WordMask → ℚ) (B : WordMask) (p : ℚ)
    (h : ∀ D, B ⊆ D → f D ≤ p) : price f B ≤ p := by
  apply sup'_le
  intro D hd
  exact h D (mem_filter.mp hd).2

theorem unchanged (f : WordMask → ℚ) (a : Antitone f) (B : WordMask) :
    price f B = f B := le_antisymm (cheapest f B _ fun _ h => a h) (safe f Subset.rfl)

variable (fee : T → ℚ) (s : ℕ)

theorem boundPrice (h : ∀ y ∈ t, ∀ j, activation (new y j)) (nn : ∀ y ∈ t, 0 ≤ fee y)
    (f : WordMask → ℚ) :
    ∑ M : WordMask, originalEntry k t aim new newTag fee s M * f M ≤
      ∑ M : WordMask, entry k t aim new newTag fee s M * price f M := by
  simp_rw [originalEntry,table_exact _ _ _ _ _ _ _ _ h,sum_mul]
  rw [sum_comm,sum_comm (s := univ) (t := t)]
  apply sum_le_sum
  intro y hy
  rw [sum_comm,sum_comm (s := univ) (t := univ (α := Fin k → Middle))]
  apply sum_le_sum
  intro x _
  have pos (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> simp
  have e := safe f (granted_subset k aim new newTag x y)
  have b := mul_le_mul_of_nonneg_left e (mul_nonneg (nn y hy)
    (pos (survivors (runs middleEnd x (new y)) = s)))
  simpa [ind,mul_ite,ite_mul,granted] using b

#print axioms boundPrice
end
end Alias29.U2754.BlockLift
