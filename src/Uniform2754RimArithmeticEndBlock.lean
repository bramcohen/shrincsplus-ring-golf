import Uniform2754RimArithmeticEndTransform
import Uniform2754RimArithmeticDef

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Finset
set_option maxHeartbeats 1500000

def incoming (T : Moments) (c h f i j : ℕ) (p : Pattern) (v : Cut) : ℤ :=
  (h.choose f : ℤ) * kernel p c f i * (h-f).choose j * T v i j

private theorem distribute {α : Type} (a : ℤ) (L : List α) (g : α → ℤ) :
    a * (L.map g).sum = (L.map (fun i => a * g i)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private theorem contract_expanded (A : ℕ) (T : Moments) (p : Pattern)
    (v : Cut) (d c h : ℕ) :
    contract A T p v d c h =
    ((List.range (h+1)).map fun f =>
      ((List.range (c+f+1)).map fun i =>
        ((List.range (h-f+1)).map fun j =>
          incoming T c h f i j p v * ((A:ℤ)-d)^(h-f-j)).sum).sum).sum := by
  simp only [contract,distribute]
  have rearrange (f i j : ℕ) :
      (h.choose f:ℤ) * ((kernel p c f i:ℤ) *
        (((h-f).choose j:ℤ) * ((A:ℤ)-d)^(h-f-j) * T v i j)) =
      incoming T c h f i j p v * ((A:ℤ)-d)^(h-f-j) := by
    unfold incoming
    ring
  simp only [rearrange]

/-- Transform of the signed blocked-site coefficients after summing the
ordered slot outcomes. The polynomial is truncated at n before evaluation. -/
def transformedBlock (n : ℕ) (hs : List ℕ) (A : ℕ) (T : Moments) : Moments :=
  fun u c h =>
    ((List.range (h+1)).map fun f =>
      ((List.range (c+f+1)).map fun i =>
        ((List.range (h-f+1)).map fun j =>
          ∑ m ∈ range (n+1), differenceEntry A (h-f-j) m *
            runSlots hs u (fun p v d => incoming T c h f i j p v * d.choose m)).sum).sum).sum

theorem transformedBlock_eq (n : ℕ) (hs : List ℕ) (A : ℕ) (T : Moments)
    (u : Cut) (c h : ℕ) (hh : h ≤ n) :
    transformedBlock n hs A T u c h = block hs A T u c h := by
  have tr (f i j : ℕ) := slotCostTransform hs u (incoming T c h f i j)
    A (h-f-j) n (by omega)
  simp only [transformedBlock, tr, block, contract_expanded, run_sum]

#print axioms transformedBlock_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
