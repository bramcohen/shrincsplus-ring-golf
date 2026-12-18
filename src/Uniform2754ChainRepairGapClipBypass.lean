import Uniform2754ChainRepairGapClipSingle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {p : Pick (Fin n)}
theorem passGate {A : Type} [Fintype A] (G : A → Prop) :
    avg (fun a => Masks.ind (G a)) ≤ 1 := by
  refine (avgMono (g:=fun _ => 1) (fun a => ?_)).trans ?_
  · unfold Masks.ind; split <;> norm_num
  cases isEmpty_or_nonempty A with
  | inl h => simp [avg]
  | inr h => exact (avgConst _).le

def lump (b c : ℕ) (g : Fin n → Status) (p : Pick (Fin n)) (r : Fin n → Choice) :=
  ∏ j,shortRaw b c (g j) (p j) (r j)

theorem unroll {m : Mask} (f : Bits 4) (c : ℕ) (X : Choice → ℚ)
    (h : weight g u b p ≠ 0) (r : Restrict b g) :
    tallyProduct u b n (atAge b g 0).card (load p) m f c X =
      ∑ l : Labeling m (Fin n),∑ i : Choices g u b f (role l),
        lump b c g p (picked i) * ∏ j,X (picked i j) := by
  have e := allLabels f c X h r m
  rw [Fintype.card_fin] at e
  rw [←e]
  refine sum_congr rfl fun l _ => ?_
  unfold single
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun i _ => by rw [prod_mul_distrib];rfl

theorem bypass {b : Fin 11} (c : ℕ) (f : Bits 4) (d m : Mask) (V : ℕ → ℚ)
    (h : weight g u b.val p ≠ 0) (r : Restrict b.val g) (hn : ∀ a,0 ≤ V a) :
    innerMenu b c u (atAge b.val g 0).card f d m V p ≤
      V ((atAge b.val g 0).card + load p false + load p true) *
        (tallyProduct u b.val n (atAge b.val g 0).card (load p) m f c (fun _ => 1) / discount m) := by
  let v := V ((atAge b.val g 0).card + load p false + load p true)
  let L := fun r => 1 / discount m * v * lump b.val c g p r
  have hd : 0 ≤ discount m := by unfold discount;split <;> norm_num
  have nv : 0 ≤ v := hn _
  have pos (z) : 0 ≤ L z := by
    refine mul_nonneg (mul_nonneg (div_nonneg zero_le_one hd) nv) (prod_nonneg fun j _ => ?_)
    rw [measured];positivity
  have eq : innerMenu b c u (atAge b.val g 0).card f d m V p =
      ∑ l : Labeling m (Fin n),∑ i : Choices g u b.val f (role l),L (picked i) * digitCost b c d (picked i) := by
    unfold innerMenu digitCost avg
    simp_rw [fun X => unroll (m:=m) f c X h r]
    simp only [mul_sum,←mul_div_assoc]
    conv_rhs =>
      arg 2;ext l;rw [←sum_div]
    rw [←sum_div]
    conv_lhs =>
      arg 1;arg 2;ext a;rw [sum_comm]
    conv_lhs => arg 1;rw [sum_comm]
    conv_lhs =>
      arg 1;arg 2;ext l;arg 2;ext a;rw [sum_comm]
    conv_lhs => arg 1;arg 2;ext l;rw [sum_comm]
    exact congrArg (· / _) (sum_congr rfl fun i _ => sum_congr rfl fun l _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun x _ => by unfold L v;ring)
  rw [eq,unroll f c _ h r]
  simp only [prod_const_one,mul_one,sum_div,mul_sum]
  refine sum_le_sum fun l _ => sum_le_sum fun i _ => ?_
  rw [←averageTest]
  refine le_trans (mul_le_mul_of_nonneg_left (passGate _) (pos _)) ?_
  unfold L v
  exact le_of_eq (by ring)
#print axioms bypass
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
