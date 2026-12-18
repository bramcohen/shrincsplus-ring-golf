import Uniform2754ChainPrefixProofOpenGlobal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk

namespace Arrival

def segment (F : ℤ → ℤ → ℚ) (g r t l : ℤ) :=
  ∑ i ∈ Ico (max 0 (l-g)) (min r (t-g)), F i l

theorem compactSum (D : Band Tile) (U : Finset Tile) (p : Tile → ℚ)
    (F : ℤ → ℤ → ℚ) (g r t : ℤ) :
    (∑ e ∈ incoming D U g r t, p e.1 * F e.2 (D.left e.1)) =
    ∑ z ∈ U.filter (fun z => D.right z = r), p z * segment F g r t (D.left z) := by
  rw [incoming,sum_filter,sum_product,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : D.right z = r
  · simp only [h,true_and,if_true,← sum_filter]
    have same : (Ico (0:ℤ) r).filter (fun i => D.left z ≤ i+g ∧ i+g<t) =
        Ico (max 0 (D.left z-g)) (min r (t-g)) := by
      ext i
      simp only [mem_filter,mem_Ico,max_le_iff,lt_min_iff]
      omega
    rw [same,segment,mul_sum]
  · simp [h]

theorem fromIntervals {D : Band Tile} {U : Finset Tile} {p : Tile → ℚ}
    {F : ℤ → ℤ → ℚ} {g N : ℤ}
    (all : ∀ z, D.allowed z → z ∈ U) (nn : ∀ z, 0 ≤ p z) (initial : ∀ t, 1 ≤ F 0 t)
    (step : ∀ r t, 0 < r → r ≤ N →
       (∑ z ∈ U.filter (fun z => D.right z = r), p z * segment F g r t (D.left z)) ≤ F r t) :
    Forward D U g N p F := by
  refine ⟨all,nn,initial,fun r t hr hN => ?_⟩
  rw [compactSum]
  exact step r t hr hN
#print axioms fromIntervals
end Arrival
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
