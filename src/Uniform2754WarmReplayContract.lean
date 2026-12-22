import Uniform2754WarmReplayPacking
import Uniform2754RimArithmeticScaleReducedCap
import Uniform2754RimArithmeticScaleAdaptiveConv

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open _root_.Uniform2754.WarmReplayDigit Finset
namespace WarmContract

def ratio (i : ℕ) : ℤ := (Nat.factorial 28 / Nat.factorial i : ℕ)
def total (h : ℕ) : ℤ := (Nat.factorial 28 : ℤ)^2 * ratio h

private theorem pair (h j : ℕ) (hh : h ≤ 28) (hj : j ≤ h) :
    ratio j * ratio (h-j) = (Nat.factorial 28 : ℤ) * ratio h * h.choose j := by
  have tab : (List.range 29).all (fun n => (List.range (n+1)).all fun i =>
      decide (ratio i * ratio (n-i) = (Nat.factorial 28 : ℤ) * ratio n * n.choose i)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at tab
  exact tab h (by omega) j (by omega)

private theorem triple (h f j : ℕ) (hh : h ≤ 28) (hf : f ≤ h) (hj : j ≤ h-f) :
    ratio f * ratio j * ratio (h-f-j) = total h * h.choose f * (h-f).choose j := by
  rw [mul_assoc,pair (h-f) j (by omega) hj]
  unfold total
  have e := pair h f hh hf
  calc
    _ = (Nat.factorial 28 : ℤ) * (ratio f * ratio (h-f)) * (h-f).choose j := by ring
    _ = _ := by rw [e]; ring

def ranks (p : Pattern) (c : ℕ) : Plane := fun f i => ratio f * Cap.kernel 28 p c f i
def inputs (T : Moments) (v : Cut) : Plane := fun i j => ratio j * T v i j
def shifts (A d : ℕ) (g : ℕ) := ratio g * ((A : ℤ)-d)^g

theorem dot_eq (A : ℕ) (T : Moments) (p : Pattern) (v : Cut) (d c h : ℕ) (hh : h ≤ 28) :
    dot c h (ranks p c) (inputs T v) (shifts A d) = total h * Cap.contract 28 A T p v d c h := by
  simp only [dot,ranks,inputs,shifts,Cap.contract,Adaptive.list_finite,mul_sum]
  refine sum_congr rfl fun f hf => ?_
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hf hj
  have e := triple h f j hh (by omega) (by omega)
  calc
    _ = (ratio f * ratio j * ratio (h-f-j)) *
        ((Cap.kernel 28 p c f i : ℤ) * T v i j * ((A : ℤ)-d)^(h-f-j)) := by ring
    _ = _ := by rw [e]; ring

theorem contract (B : ℤ) (hB : 1 ≤ B) (A : ℕ) (T : Moments) (p : Pattern) (v : Cut)
    (d c h : ℕ) (hc : c+h ≤ 28) :
    At B (28+29*h)
      (rankPack B c (ranks p c) * inputPack B (inputs T v) * shiftPack B (shifts A d))
      (total h * Cap.contract 28 A T p v d c h)
      (rankMass c (ranks p c) * inputMass (inputs T v) * shiftMass (shifts A d)) := by
  rw [←dot_eq A T p v d c h (by omega)]
  exact packed _ hB _ _ _ _ _ hc

#print axioms contract
end WarmContract
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
