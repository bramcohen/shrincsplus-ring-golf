import Uniform2754ChainRepairGapClipTally
import Uniform2754ChainRepairGapClipMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {q u b c k : ℕ} {f : Bits 4} {m : Mask}

theorem stripeBound (hc : c<4) (n : Bool → ℕ) :
    stripeProduct u b q k n m f c (fun _ => 1) ≤
      ((∏ a : Bool,(8:ℚ)^room (Paired.hue (m:=m)) n a) * 24^m.card) := by
  have warm1 := pow_le_one₀ (singlePos (u:=u) (b:=b) (f:=f) (c:=c) .centered none none) (warm hc) (n:=k)
  have cool1 := pow_le_one₀ (singlePos (u:=u) (b:=b) (f:=f) (c:=c) .pending none none)
    (show _ ≤ 1 from cool hc none) (n:=q-n false-n true-k)
  have core := mul_le_mul warm1 cool1 (pow_nonneg (singlePos ..) _) zero_le_one
  rw [one_mul] at core
  unfold stripeProduct
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => singlePos ..)
    (prod_nonneg fun _ _ => by positivity)
  · refine le_trans (mul_le_mul_of_nonneg_right core
      (prod_nonneg fun _ _ => pow_nonneg (singlePos ..) _)) ?_
    rw [one_mul]
    refine prod_le_prod (fun _ _ => pow_nonneg (singlePos ..) _) fun a _ =>
      pow_le_pow_left₀ (singlePos ..) ?_ _
    exact cool hc (some a)
  rw [Fintype.prod_prod_type]
  suffices (∏ i : ↥m,∏ o : Bool,single u b f (some (i.val,o)) .pending
      (some (side i.val)) c (fun _ => 1)) ≤ ∏ _ : ↥m,(24:ℚ) by simpa [Paired.hue] using this
  refine prod_le_prod (fun _ _ => prod_nonneg fun _ _ => singlePos ..) fun i _ => ?_
  rw [Fintype.prod_bool]
  exact (mul_le_mul (assignedCost hc _ true) (assignedCost hc _ false)
    (singlePos ..) (by norm_num)).trans (by norm_num)

theorem tallyBound (hc : c<4) (n : Bool → ℕ) :
    tallyProduct u b q k n m f c (fun _ => 1) / discount m ≤
      (slotMass (n false) (n true) m:ℚ)/4 := by
  let a := demand (Paired.hue (m:=m)) false / 2
  let z := demand (Paired.hue (m:=m)) true / 2
  have even : ∀ m : Mask, demand (Paired.hue (m:=m)) false % 2=0 ∧
                       demand (Paired.hue (m:=m)) true % 2=0 := by decide +kernel
  have eq := even m
  have e : demand (Paired.hue (m:=m)) false=2*a := by unfold a;omega
  have t : demand (Paired.hue (m:=m)) true=2*z := by unfold z;omega
  have add : m.card=a+z := by have h := demandSum (m:=m);omega
  rw [tallyProduct]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (stripeBound hc n) (Nat.cast_nonneg _)) (by unfold discount;split <;> norm_num)) ?_
  simp only [slotMass,Fintype.prod_bool,room,e,t,add,pow_add,halfMass,discount]
  split <;> simp <;> ring_nf <;> exact le_rfl
#print axioms tallyBound
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
