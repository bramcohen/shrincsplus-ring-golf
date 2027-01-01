import Uniform2754ChainOrderedProofNativeMoments
import Uniform2754ChainOrderedProofNativeLookup

/-! # Compact zero-table `chart41` replacing `Uniform2754ChainOrderedProofNativeChart41` (C5a)

Precomputes the `15 × 15 = 225` nonzero entries of `chart41` (`p = 40`, `d ∈ 3..17`, `a + r ≤ 4`)
into a flat `375`-element `Array ℕ` directly from `Census.Moments.{first, second, due}`,
proving `audit41 : Audited 40 chart41` structurally with zero table literals.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice
open Contacts Paths Finset Batch
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Census.Moments

set_option maxHeartbeats 50000000
set_option maxRecDepth 18000

def pair41Arr : Array (ℚ × ℚ) :=
  Array.ofFn fun (i : Fin 15) =>
    (Census.Moments.first 40 (i.val + 3), Census.Moments.second 40 (i.val + 3))

def due41Arr : Array (Array ℚ) :=
  Array.ofFn fun (a : Fin 6) =>
    Array.ofFn fun (r : Fin 5) => Census.Moments.due 40 a.val r.val

def chart41Arr : Array ℕ :=
  Array.ofFn fun (idx : Fin 375) =>
    let dOff := idx.val / 25
    let rem := idx.val % 25
    let a := rem / 5
    let r := rem % 5
    if 4 < a + r then 0
    else
      let p := pair41Arr[dOff]'(by rw [pair41Arr, Array.size_ofFn]; omega)
      let d1 := (due41Arr[a]'(by rw [due41Arr, Array.size_ofFn]; omega))[r]'(by
        simp [due41Arr]; omega)
      let d2 := (due41Arr[a + 1]'(by rw [due41Arr, Array.size_ofFn]; omega))[r]'(by
        simp [due41Arr]; omega)
      ⌈((2 ^ 72 : ℕ) : ℚ) * (p.1 * d1 + p.2 * d2)⌉₊

def chart41 (d a r : ℕ) : ℕ :=
  if h : 3 ≤ d ∧ d ≤ 17 ∧ a + r ≤ 4 then
    chart41Arr[(d - 3) * 25 + a * 5 + r]'(by rw [chart41Arr, Array.size_ofFn]; omega)
  else 0

theorem chart41_eq (d a r : ℕ) (h3 : 3 ≤ d) (h17 : d ≤ 17) (har : a + r ≤ 4) :
    chart41 d a r = ⌈((2 ^ 72 : ℕ) : ℚ) *
      (Census.Moments.first 40 d * Census.Moments.due 40 a r +
       Census.Moments.second 40 d * Census.Moments.due 40 (a + 1) r)⌉₊ := by
  have h : 3 ≤ d ∧ d ≤ 17 ∧ a + r ≤ 4 := ⟨h3, h17, har⟩
  have hdiv25 : ((d - 3) * 25 + a * 5 + r) / 25 = d - 3 := by omega
  have hmod25 : ((d - 3) * 25 + a * 5 + r) % 25 = a * 5 + r := by omega
  have hdiv5 : (a * 5 + r) / 5 = a := by omega
  have hmod5 : (a * 5 + r) % 5 = r := by omega
  have hnot : ¬ (4 < a + r) := by omega
  have hd : d - 3 + 3 = d := by omega
  simp only [chart41, dif_pos h, chart41Arr, Array.getElem_ofFn, hdiv25, hmod25, hdiv5, hmod5,
    hnot, ite_false, pair41Arr, due41Arr, hd]

theorem audit41 : Audited 40 chart41 := by
  intro j hj a r _
  by_cases h : 4 < a + r
  · have h0 : chart41 j a r = 0 := by
      simp [chart41, show ¬ (a + r ≤ 4) by omega]
    rw [h0]
    simp [Census.Packed.price, Census.cut4 40 j a r (by decide) h]
  · have len : j ∈ Icc 3 17 := hj
    obtain ⟨hl, hu⟩ := mem_Icc.mp len
    rw [Census.Packed.price, lateEq _ _ _ _ (by decide), latePrice]
    exact chart41_eq j a r hl hu (by omega)

#print axioms audit41
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice
