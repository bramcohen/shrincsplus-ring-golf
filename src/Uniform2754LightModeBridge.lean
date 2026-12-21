import Uniform2754LightMask
import Uniform2754ChainRadiusProofJointShiftTags
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

/-!
UNTESTED (not built by the author).

`modeWord` is the Init-only `modeWordN` on the table of true unit coefficients.  The conditions
`pending d = h ∧ paid j d` and the nonemptiness of `needMask i d` are decided for the sixteen mask codes,
the sum over `Mask` is converted by `maskSum`.
-/

theorem lightCond (n : ℕ) (hn : n < 16) (h j : Bool) :
    (pending (_root_.Uniform2754.LightCost.maskOf n) = h ∧
      paid j (_root_.Uniform2754.LightCost.maskOf n) = true) ↔
    (_root_.Uniform2754.LightCost.pendingN n == h.toNat &&
      _root_.Uniform2754.LightCost.paidN j.toNat n) = true := by
  revert h j
  interval_cases n <;> decide

theorem lightNeed (n : ℕ) (hn : n < 16) (i : Bool) :
    (needMask i (_root_.Uniform2754.LightCost.maskOf n)).Nonempty ↔
      (_root_.Uniform2754.LightCost.needN i.toNat n != 0) = true := by
  revert i
  interval_cases n <;> decide

theorem modeWord_eq (u b k : ℕ) (n : Bool → ℕ) (i j : Bool) (s : ℕ) (h : Bool) (t : Fin 4) :
    modeWord u b k n i j s h t =
      _root_.Uniform2754.LightCost.modeWordN
        (fun iN v d s => unitCoeff u b k n
          (needMask (iN == 1) (_root_.Uniform2754.LightCost.maskOf d)) (v == 1)
          (_root_.Uniform2754.LightCost.maskOf d) s)
        i.toNat j.toNat s h.toNat t.val := by
  unfold modeWord _root_.Uniform2754.LightCost.modeWordN
  rw [_root_.Uniform2754.LightCost.maskSum, _root_.Uniform2754.LightCost.sumTo_eq_range,
    _root_.Uniform2754.LightCost.sumTo_eq_range]
  refine sum_congr rfl fun d hd => ?_
  have hd := mem_range.mp hd
  by_cases hc : pending (_root_.Uniform2754.LightCost.maskOf d) = h ∧
      paid j (_root_.Uniform2754.LightCost.maskOf d) = true
  · have hc' := (lightCond d hd h j).mp hc
    rw [if_pos hc, if_pos hc']
    have hne := lightNeed d hd i
    unfold portion _root_.Uniform2754.LightCost.portionN
    by_cases hm : (needMask i (_root_.Uniform2754.LightCost.maskOf d)).Nonempty
    · have hm' := hne.mp hm
      simp only [if_pos hm, hm']
      cases i <;> simp
    · have hm' : ¬ ((_root_.Uniform2754.LightCost.needN i.toNat d != 0) = true) :=
        fun x => hm (hne.mpr x)
      simp only [if_neg hm, if_neg hm']
      cases i <;> simp
  · have hc' : ¬ ((_root_.Uniform2754.LightCost.pendingN d == h.toNat &&
        _root_.Uniform2754.LightCost.paidN j.toNat d) = true) :=
      fun x => hc ((lightCond d hd h j).mpr x)
    rw [if_neg hc, if_neg hc']

#print axioms modeWord_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
