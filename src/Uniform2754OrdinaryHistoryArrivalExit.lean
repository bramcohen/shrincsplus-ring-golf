import Uniform2754OrdinaryHistoryArrivalPlain
import Uniform2754OrdinaryHistoryDutyCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u k : ℕ} {g : H → Status}
    {z : ℚ} {m : Mask} {C : RowCost H}

def boundOf {T : Type} (s : Finset T) (f : T → ℚ) :=
  (insert 0 (s.image f)).sup' (insert_nonempty ..) id

theorem boundPos {T : Type} (s : Finset T) (f : T → ℚ) : 0 ≤ boundOf s f :=
  le_sup' (f:=id) (mem_insert_self ..)

theorem boundGe {T : Type} (s : Finset T) (f : T → ℚ) {t : T} (h : t ∈ s) :
    f t ≤ boundOf s f :=
  le_sup' (f:=id) (mem_insert_of_mem (mem_image_of_mem f h))

def lastCost (u k : ℕ) (z : ℚ) (C : RowCost H) : Strategy H :=
  fun m g r =>
    let v := afterwards 7 g defer r
    let F := C m g r
    plainKeep u 8 k v F + boundOf (available u 8 v) F / z^k * (1+z/32)^Fintype.card H

def peak (g : H → Status) (u : ℕ) (f : Fin 4 → Bool) (l : Mask) (F : (H → Choice) → ℚ) :=
  boundOf (univ : Finset (Σ a : Labeling l H,Choices g u 7 f (role a))) (fun j => F (picked j.2))

theorem peakGe (g : H → Status) (u : ℕ) (f : Fin 4 → Bool) (l : Mask)
    (F : (H → Choice) → ℚ) (a : Labeling l H) (i : Choices g u 7 f (role a)) :
    F (picked i) ≤ peak g u f l F := by
  let I := Σ x : Labeling l H,Choices g u 7 f (role x)
  let y : I := ⟨a,i⟩
  have e := boundGe (univ : Finset I) (fun j => F (picked j.2)) (t:=y) (mem_univ y)
  exact e

def perMask (g : H → Status) (u k : ℕ) (z : ℚ) (f : Fin 4 → Bool)
    (l m : Mask) (C : RowCost H) :=
  let F := lastCost u k z C m g
  let B := peak g u f l F
  jointSum g u 7 f l defer (kept (b:=7) k l g (afterCost 7 m (lastCost u k z C m) g)) /
    (radix 7:ℚ)^Fintype.card H + allowance (Fintype.card H) k l z (B/rebate l)

omit [Fintype H] [DecidableEq H] in
theorem afterBound {B : ℚ} (hB : 0 ≤ B)
    {V : Amount H} (r : H → Choice) (t : H → Fin (radix 7))
    (h : V g r ≤ B) :
    afterCost 7 m V g r t ≤ B := by
  have : Nonempty (Fin (radix 7)) := ⟨⟨0,(Paths.limits 7).1⟩⟩
  have one (P : Fin (radix 7) → Prop) : avg (fun i => Masks.ind (P i)) ≤ 1 := by
    rw [← avgConst (A:=Fin (radix 7)) 1]
    apply avgMono
    intro i
    unfold Masks.ind
    split <;> norm_num
  unfold afterCost
  apply le_trans (mul_le_mul_of_nonneg_left h (nonnegAvg _))
  exact (mul_le_mul_of_nonneg_right (one _) hB).trans (by rw [one_mul])

theorem maskBound (hu : Width u) (h : domain 7 g) (k : ℕ) (hz : 1 ≤ z)
    (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :
    jointSum g u 7 f l defer (afterCost 7 m (costRows u C m) g) /
      (radix 7:ℚ)^Fintype.card H ≤ perMask g u k z f l m C := by
  let F := lastCost u k z C m g
  let B := peak g u f l F
  have nn : 0 ≤ B := boundPos ..
  let V := afterCost 7 m (costRows u C m) g
  let R := fun r t => min B (V r t)
  have cap (a : Labeling l H) (i : Choices g u 7 f (role a)) :
      costRows u C m g (picked i) ≤ F (picked i) := by
    exact plainBound hu (next h i) hz (boundPos ..) (fun _ hr => boundGe _ _ hr)
  have eq : jointSum g u 7 f l defer V = jointSum g u 7 f l defer R := by
    unfold jointSum
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
    have lim := peakGe g u f l F a i
    have le : V (picked i) t ≤ B := afterBound (m:=m) (g:=g) (V:=costRows u C m) nn (picked i) t ((cap a i).trans lim)
    exact congrArg (fun x => (∏ j,cost (g j) u 7 (defer (picked i) j) (picked i j))*x) (min_eq_right le).symm
  change jointSum g u 7 f l defer V / _ ≤ _
  rw [eq]
  apply (deferredCut (m:=l) (f:=f) hu h k hz nn
    (V:=R) (fun _ _ => min_le_left ..)).trans
  unfold perMask
  dsimp only
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold jointSum
  refine sum_le_sum fun a _ => sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold kept
  split
  · exact (min_le_right B (V (picked i) t)).trans (mul_le_mul_of_nonneg_left (cap a i)
      (nonnegAvg (fun y => matchesMask 7 m (picked i) t y)))
  exact le_rfl

#print axioms maskBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
