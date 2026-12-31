import Uniform2752LargeFirstPrefix
import Uniform2752LargeFirstTotals
import Uniform2752LargeRetained

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section
set_option autoImplicit false

abbrev FirstState := Fin 34 × Fin 8

def firstMass (k : Fin 3) (q : ℕ) (i : FirstState) : ℚ :=
  let u := 16 * 2^k.val
  if i.2 = 0 then ((q.choose i.1.val * (u-1)^(q-i.1.val) : ℕ) : ℚ) / ((u^q : ℕ) : ℚ)
  else 0

theorem firstMass_nonneg (k : Fin 3) (q : ℕ) (i : FirstState) : 0 ≤ firstMass k q i := by
  unfold firstMass
  dsimp
  split
  · positivity
  · exact le_rfl

/-- The first allowed modification is in block (j+1)/4. Guard counts
depend on the oldest of the three retained activity flags. -/
structure FirstRow (j : ℕ) where
  pre : List (Layer FirstState)
  head : Marked FirstState
  tail : List (Marked FirstState)
  splitAt : pre.length = (j+1)/4
  blocks : pre.length + 1 + tail.length = 11
  normal : ℚ
  normal_nonneg : 0 ≤ normal
  guard : Bool → Fin 34 → ℚ

namespace FirstRow
variable {j : ℕ}

def terminal (s : FirstRow j) (i : FirstState) := s.guard (decide (4 ≤ i.2.val)) i.1

def cost (s : FirstRow j) (k : Fin 3) (q e : ℕ) : ℚ :=
  ∑ i, firstMass k q i * (exactPrefix true s.terminal s.pre s.head s.tail s.normal i -
    if e = 1 then 0 else exactPrefix false s.terminal s.pre s.head s.tail s.normal i)

def directedCost (s : FirstRow j) (k : Fin 3) (q e : ℕ) : ℚ :=
  ∑ i, firstMass k q i *
    (roundPrefix true s.terminal s.pre s.head s.tail s.normal s.normal_nonneg i -
      if e = 1 then 0 else roundPrefix false s.terminal s.pre s.head s.tail s.normal s.normal_nonneg i)

theorem cost_le (s : FirstRow j) (k : Fin 3) (q e : ℕ) :
    s.cost k q e ≤ s.directedCost k q e := by
  simpa only [cost,directedCost,decide_eq_true_eq] using
    prefix_bound (firstMass k q) s.terminal s.pre s.head s.tail s.normal s.normal_nonneg
      (decide (e = 1)) (firstMass_nonneg k q)
end FirstRow

#print axioms FirstRow.cost_le
#print axioms firstMass_nonneg

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000

/-- Rows are needed only inside the specified date set and only for
supported triple or other cases. -/
def Quoted (k : Fin 3) (q : ℕ) (J : Finset ℕ) (R : Rate) (cap : ℕ → ℕ → Bool → ℚ) :=
  ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j ∈ J, ∀ b, supported k j b →
    ∃ row : SweepMatrix.FirstRow j,
      value (firstPlan q (R e j b)) k e j b ≤ row.cost k q e ∧
      row.directedCost k q e ≤ cap e j b

def bill (k : Fin 3) (q : ℕ) (J : Finset ℕ) (cap : ℕ → ℕ → Bool → ℚ) :=
  ∑ e ∈ MiddleBand.endpoints false (fourth k q), ∑ j ∈ J,
    ∑ b : Bool, if supported k j b then cap e j b else 0

theorem quoted_le {k : Fin 3} {q : ℕ} {J : Finset ℕ} {R : Rate} {cap : ℕ → ℕ → Bool → ℚ}
    (lo : 29 ≤ q) (hi : q ≤ 45) (valid : ∀ j ∈ J, j < 36) (h : Quoted k q J R cap) :
    (∑ j ∈ J, prob q (fun a r =>
      deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) ≤ bill k q J cap := by
  refine (dates_le lo hi k J valid R).trans ?_
  refine sum_le_sum fun e he => sum_le_sum fun j hj => sum_le_sum fun b _ => ?_
  by_cases ok : supported k j b
  · obtain ⟨row,physical,numeric⟩ := h e he j hj b ok
    simp only [if_pos ok]
    exact physical.trans ((row.cost_le k q e).trans numeric)
  · simp only [if_neg ok,le_refl]

open MiddleBand

theorem first_row {k : Fin 3} {q : ℕ} {R : Rate} {cap : ℕ → ℕ → Bool → ℚ}
    (lo : 29 ≤ q) (hi : q ≤ 45) (h : Quoted k q (range 26) R cap)
    (budget : W k q * (bill k q (range 26) cap + spillS (Event.width k) q) ≤ firstPrice k q) :
    W k q * ((∑ j ∈ range 26, prob q (fun a r =>
      deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) + spillS (Event.width k) q) ≤ firstPrice k q := by
  have bound := quoted_le (J := range 26) lo hi (fun j hj => (mem_range.mp hj).trans (by decide)) h
  exact (mul_le_mul_of_nonneg_left (add_le_add bound le_rfl) (W_nonneg k q)).trans budget

theorem middle_row {k : Fin 3} {q : ℕ} {R : Rate} {cap : ℕ → ℕ → Bool → ℚ}
    (lo : 29 ≤ q) (hi : q ≤ 45) (h : Quoted k q (Ico 26 36) R cap)
    (budget : W k q * bill k q (Ico 26 36) cap ≤ midPrice k q) :
    W k q * (∑ j ∈ Ico 26 36, prob q (fun a r =>
      deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) ≤ midPrice k q := by
  have bound := quoted_le (J := Ico 26 36) lo hi (fun _ hj => (mem_Ico.mp hj).2) h
  exact (mul_le_mul_of_nonneg_left bound (W_nonneg k q)).trans budget

#print axioms first_row
#print axioms middle_row
#print axioms quoted_le

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
