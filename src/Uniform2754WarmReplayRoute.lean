import Uniform2754WarmReplayContract
import Uniform2754RimArithmeticScalePool

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
open _root_.Uniform2754.WarmReplayDigit

abbrev Group := Pool.Hist (Cut × ℕ)
abbrev Routes := List (Pattern × Group)

/-- Group all endpoint and shift contributions for one rank pattern. -/
def message (B : ℤ) (A : ℕ) (T : Moments) (L : Group) :=
  Pool.eval L fun z => inputPack B (inputs T z.1) * shiftPack B (shifts A z.2)

def weight (A : ℕ) (T : Moments) (L : Group) :=
  (L.map fun z => |z.2| * (inputMass (inputs T z.1.1) * shiftMass (shifts A z.1.2))).sum

def packedSum (B : ℤ) (A : ℕ) (T : Moments) (L : Routes) (c : ℕ) :=
  (L.map fun z => rankPack B c (ranks z.1 c) * message B A T z.2).sum

def mass (A : ℕ) (T : Moments) (L : Routes) (c : ℕ) :=
  (L.map fun z => rankMass c (ranks z.1 c) * weight A T z.2).sum

def answer (A : ℕ) (T : Moments) (L : Routes) (c h : ℕ) :=
  (L.map fun z => Pool.eval z.2 fun y => Cap.contract 28 A T z.1 y.1 y.2 c h).sum

theorem grouped (B : ℤ) (hB : 1 ≤ B) (A : ℕ) (T : Moments) (p : Pattern) (L : Group)
    (c h : ℕ) (hc : c+h ≤ 28) :
    At B (28+29*h) (rankPack B c (ranks p c) * message B A T L)
      (total h * Pool.eval L (fun z => Cap.contract 28 A T p z.1 z.2 c h))
      (rankMass c (ranks p c) * weight A T L) := by
  induction L with
  | nil => simpa [message,Pool.eval,weight] using zero B (28+29*h)
  | cons z L ih =>
    have entry := (contract B hB A T p z.1.1 z.1.2 c h hc).scale z.2
    rw [mul_assoc (rankPack _ _ _),mul_left_comm z.2 (rankPack _ _ _),
      mul_left_comm z.2 (total h),mul_assoc (rankMass _ _),mul_left_comm |z.2| (rankMass _ _)] at entry
    unfold message weight at ih ⊢
    simp only [Pool.eval_cons,List.map_cons,List.sum_cons,mul_add]
    exact entry.add ih (by omega)

theorem collected (B : ℤ) (hB : 1 ≤ B) (A : ℕ) (T : Moments) (L : Routes)
    (c h : ℕ) (hc : c+h ≤ 28) :
    At B (28+29*h) (packedSum B A T L c) (total h * answer A T L c h) (mass A T L c) := by
  induction L with
  | nil => simpa [packedSum,answer,mass] using zero B (28+29*h)
  | cons z L ih =>
    unfold packedSum answer mass at ih ⊢
    simp only [List.map_cons,List.sum_cons,mul_add]
    exact (grouped B hB A T z.1 z.2 c h hc).add ih (by omega)

/-- Check one claimed signed digit by exhibiting the quotient at the next
position. Integer division proposes the quotient. The residual inequality
checks that it is a valid witness. -/
def compareDigit (B : ℤ) (t : ℕ) (x a m : ℤ) : Bool :=
  let k := (x - a * B^t + B^(t+1)/2) / B^(t+1)
  decide (|a| ≤ m ∧ |x - (a+B*k)*B^t| * B ≤ m*B^t)

theorem compare_ok {B : ℤ} {t : ℕ} {x a m : ℤ}
    (h : compareDigit B t x a m = true) : At B t x a m := by
  unfold compareDigit at h
  dsimp only at h
  exact ⟨(of_decide_eq_true h).1,_,(of_decide_eq_true h).2⟩

theorem total_pos (h : ℕ) (hh : h ≤ 28) : 0 < total h := by
  have tab : (List.range 29).all (fun i => decide (0 < total i)) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at tab
  exact tab h (by omega)

theorem verify {B : ℤ} (hB : 1 ≤ B) (A : ℕ) (T : Moments) (L : Routes)
    (c h : ℕ) (hc : c+h ≤ 28) (v m : ℤ)
    (bound : mass A T L c + m < B)
    (check : compareDigit B (28+29*h) (packedSum B A T L c % B^(29*(29-c)))
      (total h*v) m = true) : answer A T L c h = v := by
  have x := (collected B hB A T L c h hc).reduce (r:=29*(29-c)) (by omega)
  exact mul_left_cancel₀ (ne_of_gt (total_pos h (by omega))) (x.unique (compare_ok check) bound)

#print axioms verify
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
