import Uniform2754IncompleteWaveSlipParts
import Uniform2754IncompleteWaveSlipDraw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
namespace Slip

def price : Slip n → ℕ → ℚ≥0
  | .empty, l => if l = 0 then 1 else 0
  | .pick t X, l =>
    testFee t ((pick t X).part true) ((pick t X).part false) l
  | .side _ u, l => u.price l
  | .scale c u, l => c * u.price l
  | .pair u v, l => ∑ r ∈ range (l+1), u.price r * v.price (l-r)

def cell (z : Slip n) (E F : Finset (Fin n)) (l : ℕ) :=
  if z.part true = E ∧ z.part false = F then z.price l else 0

theorem namesEq {z : Slip n} {E F : Finset (Fin n)}
    (h : z.part true = E ∧ z.part false = F) : z.names = E ∪ F := by
  rw [←h.1,←h.2,z.parts]

theorem pairCell (u v : Slip n) (dis : Disjoint u.names v.names)
    (E F : Finset (Fin n)) (l : ℕ) :
    (pair u v).cell E F l ≤
      ∑ X ∈ E.powerset, ∑ Y ∈ F.powerset, ∑ r ∈ range (l+1),
        u.cell X Y r * v.cell (E \ X) (F \ Y) (l-r) := by
  rw [cell]
  split
  next h =>
    obtain ⟨e,a⟩ := restParts dis h.1
    obtain ⟨f,b⟩ := restParts dis h.2
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_powerset.mpr e))
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_powerset.mpr f))
    simp [price,cell,a,b]
  exact zero_le

theorem pickSum (t : Test) (A E F : Finset (Fin n)) (l : ℕ) :
    ∑ X ∈ A.powerset, (pick t X).cell E F l ≤ testFee t E F l := by
  by_cases inc : E ∪ F ∈ A.powerset
  · rw [sum_eq_single_of_mem (E ∪ F) inc]
    · rw [cell]
      split
      next h => rw [price,h.1,h.2]
      exact zero_le
    intro X _ ne
    exact if_neg fun h => ne (namesEq (z:=pick t X) h)
  refine le_trans (le_of_eq (sum_eq_zero ?_)) zero_le
  intro X hx
  rw [cell,if_neg]
  intro h
  have e : X = E ∪ F := namesEq h
  exact inc (e ▸ hx)

#print axioms pairCell
#print axioms pickSum
end Slip
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
