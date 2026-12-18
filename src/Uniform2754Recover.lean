import Alias29IntegerAdjusted
import Alias29PayCases
namespace Short2755.Primary.RootGame.Alias29.Reentry
def earlyTag (j k t i : ℕ) : Bool := decide (j < 10 ∧ t < 7 ∧ k ≠ 0 ∧ i ≠ 0)
theorem earlyValid (j k : ℕ) : validTag k (earlyTag j k) := by
  intro t i h
  simp only [earlyTag, decide_eq_false_iff_not]
  omega
end Short2755.Primary.RootGame.Alias29.Reentry

namespace Alias29.Integer.Recover
open FastRows
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
-- Only edge sees the modified index. Shapes and selection rates keep the real index.
theorem clock (j : Nat) : ¬ max 8 j < 8 ∧ (max 8 j < 10 ↔ j < 10) := by omega
def groupDebt (j b s k a c x y tx ty q p D : Nat) (U F : Nat → Nat) : Triple :=
  let t := k+a+c
  let rem := min y (q-t-x)
  let tz := min ty rem
  let d := D^(a+c)
  if t+x+rem≥11 then ⟨ceil (p*plainTail b s k a c U) d*2^(2*tx+tz),0,0⟩
  else
    let m := ceil (p*S) (d*divisor b k a c)
    total3 (fun i => edge (max 8 j) b s k a c i m (fun h => F (tagKey i (t-i) x rem h tx tz))) (t+1)
def fastStep (u q j k x y z tx ty tz : Nat) (U F : Nat → Nat) :=
  let D := den u j
  let s := start u j
  let n := q-k-x-y-z
  let v := poly n y z ty tz (num u j) D
  let busy := rare u q j k U*2^(3*tx+2*ty+tz)
  let t := total3 (fun c => total3 (fun a =>
    let p := coef v a c
    if p=0 ∨ blocked s a c then ⟨0,0,0⟩ else
    groupDebt j (shape j) s k a c x y tx ty q p D U F)
      (if s≥2 then 1 else min (6-c) (min (n+z) (q-k-x-c))+1))
      (if s=4 then 1 else min 6 (q-k-x)+1)
  finish ⟨busy+t.flat,t.zero,t.many⟩
def fastAt (u q j : Nat) (U F : Nat → Nat) :=
  unfoldKey fun k x y z tx ty tz =>
  canon k fun k => canon x fun x => canon y fun y => canon z fun z =>
  canon tx fun tx => canon ty fun ty => canon tz fun tz =>
    fastStep u q j k x y z tx ty tz U F
def phase (u q : Nat) : Nat → Nat → Nat
  | 0 => stopAt q
  | d+1 => fastAt (firstWidth u (10-d)) q (10-d)
      (memo (uniform (firstWidth u (11-d)) q d)) (memo (phase (firstWidth u (11-d)) q d))
def launch (u q k : Nat) :=
  if k≥11 then merge (uniform u q 11 k) else memo (phase u q 11) k
def finishAt (u q r : Nat) :=
  summ (fun k => choose q k*(u-1)^(q-k)*((launch u q k >>> (W*r)) % B)) (q+1)

theorem pilot : finishAt 16 2 0 = 835503891037257347780 ∧
    finishAt 16 2 16 = 16681904372577331326 := by decide +kernel
theorem pilot32x2 : finishAt 32 2 0 = 899009368062861212350 ∧
    finishAt 32 2 16 = 16721960407579614044 := by decide +kernel
theorem pilot64x2 : finishAt 64 2 0 = 1049825168781490916384 ∧
    finishAt 64 2 16 = 16880179494471133404 := by decide +kernel
theorem pilot16x3 : finishAt 16 3 0 = 87671308985710467204066 ∧
    finishAt 16 3 16 = 3789068300624581001510 := by decide +kernel
theorem pilot32x3 : finishAt 32 3 0 = 180927069683223877248420 ∧
    finishAt 32 3 16 = 6955096452415414738763 := by decide +kernel
theorem pilot64x3 : finishAt 64 3 0 = 411996198849019595634183 ∧
    finishAt 64 3 16 = 13648574947351124644601 := by decide +kernel
theorem pilot16x4 : finishAt 16 4 0 = 5688174429855919733987914 ∧
    finishAt 16 4 16 = 410711232850941518165295 := by decide +kernel
theorem pilot32x4 : finishAt 32 4 0 = 22738115070691970256873630 ∧
    finishAt 32 4 16 = 1439993720937655397203015 := by decide +kernel
theorem pilot64x4 : finishAt 64 4 0 = 101533637277712569398649562 ∧
    finishAt 64 4 16 = 5570871990738371700109731 := by decide +kernel
#print axioms pilot64x4
end Alias29.Integer.Recover
