import Uniform2754ChainRepairGapClipEstimate

/-! When both side loads vanish, every nonempty fitting mask demands
a label that is unavailable. Only the two unlabelled powers remain. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {n u k : ℕ} {s : Summary}


private theorem noLabels : ∀ m : Mask,
    (∏ a, (counts 0 0 a).descFactorial (demand (Paired.hue (m:=m)) a)) =
      if m.Nonempty then 0 else 1 := by decide +kernel

def freePower (u b n k c : ℕ) (X : Choice → ℚ) :=
  single u b (fun _ => false) none .centered none c X ^ k *
  single u b (fun _ => false) none .pending none c X ^ (n-k)

theorem freeTally (u b n k c : ℕ) (f : Fin 4 → Bool) (X : Choice → ℚ) :
    tallyProduct u b n k (counts 0 0) ∅ f c X = freePower u b n k c X := by
  rw [tallyProduct,noLabels,stripeProduct]
  simp [counts,room]
  rfl

def prefixPower (u n : ℕ) (b : Fin 11) (c k : ℕ) :=
  avg fun a : Fin (radix b.val) => ∑ z : Masks.Mask,
    orientation (fixedMask c ∅) z *
      freePower u b.val n k c (fun r => stripAt b c r a z)

theorem shortCell_free (u n : ℕ) (b : Fin 11) {c : ℕ} (hc : c < 4) (k : ℕ) (V : ℕ → ℚ) :
    shortCell u n b c k false V 0 0 = V k * prefixPower u n b c k := by
  unfold shortCell
  refine Eq.trans ?_ (avgConst (A := Bits 4) _)
  congr 1
  funext f
  rw [sum_eq_single ∅]
  · have e : needMask false ∅ = ∅ := by decide +kernel
    have h : fits c ∅ := by simp [fits]
    simp only [Masks.ind,if_pos h,one_mul,e,freeTally,discount,Finset.not_nonempty_empty,ite_false,
      div_one, Nat.add_zero, prefixPower,avg,←mul_div_assoc,mul_sum]
    apply congrArg (· / _)
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro z _
    ring
  · intro d _ ne
    rw [Masks.ind]
    split
    · rename_i fit
      obtain ⟨a,t⟩ := nonempty_iff_ne_empty.mpr ne
      have small := fit a t
      have h : (needMask false d).Nonempty := by
        refine ⟨⟨a.val+1,by omega⟩,?_⟩
        simp only [needMask,mem_filter,mem_univ,true_and,if_neg (by omega : a.val+1 ≠ 0)]
        simpa using t
      simp only [tallyProduct,noLabels,if_pos h,Nat.cast_zero,zero_mul,mul_zero]
      simp [avg]
    · exact zero_mul _
  · simp

#print axioms shortCell_free
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
