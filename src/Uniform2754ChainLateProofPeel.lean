import Uniform2754ChainLateProofSeparable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Paired Reentry.Paired.Forest Paths Single
open _root_.Alias29.CDF
variable {B D : Type} [Fintype B] [DecidableEq B]

theorem peelFactor (w f : B → ℚ) (P : (B → ℕ) → ℚ) (n : ℕ) :
    convolution w (fun h => P h * ∏ b, f b ^ h b) n 0 =
      convolution (fun b => w b * f b) P n 0 := by
  rw [← allLabelsSum,← allLabelsSum]
  simp only [Pi.zero_apply,zero_add]
  apply sum_congr rfl
  intro g _
  rw [← typeProduct g f,prod_mul_distrib]
  ring

theorem peelExpansion (w : B → ℚ) (S : Finset D) (c : D → ℚ)
    (F : D → B → ℚ) (P : (B → ℕ) → ℚ) (n : ℕ) :
    convolution w (fun h => P h * expansion S c F h) n 0 =
      ∑ d ∈ S, c d * convolution (fun b => w b * F d b) P n 0 := by
  simp_rw [← peelFactor]
  simp only [← allLabelsSum,Pi.zero_apply,zero_add,expansion,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro g _
  ring

theorem peelMean [Fintype D] (w : B → ℚ) (P : (B → ℕ) → ℚ)
    (F : D → (B → ℕ) → ℚ) (n : ℕ) :
    convolution w (fun h => P h * avg (fun d => F d h)) n 0 =
      avg (fun d => convolution w (fun h => P h * F d h) n 0) := by
  simp only [← allLabelsSum,Pi.zero_apply,zero_add,avg]
  simp_rw [← mul_div_assoc,div_mul_eq_mul_div,mul_sum,sum_mul]
  rw [←sum_div,sum_comm]

theorem peelSlot (w : B → ℚ) (P : (B → ℕ) → ℚ) (n j : ℕ)
    (q : Fin 11 → B → Choice) (b : Fin 11) (d : Mask) (hb : 4*b.val ≤ j) :
    convolution w (fun h => P h * slotByType j h q b d) n 0 =
      avg (fun a : Fin (Paths.radix b.val) => ∑ z : Masks.Mask,
        orientation (fixedMask (j-4*b.val) d) z *
          convolution (fun v => w v * stripAt b (j-4*b.val) (q b v) a z) P n 0) := by
  let F := fun (a : Fin (Paths.radix b.val)) (z : Masks.Mask) (v : B) =>
    stripAt b (j-4*b.val) (q b v) a z
  let c := orientation (fixedMask (j-4*b.val) d)
  have e (h) : slotByType j h q b d = avg (fun a => expansion univ c (F a) h) := by
    rw [slotByType,if_pos hb]
    rfl
  simp_rw [e]
  rw [peelMean w P (fun a => expansion univ c (F a))]
  apply congrArg avg
  funext a
  exact peelExpansion w univ c (F a) P n

#print axioms peelSlot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
