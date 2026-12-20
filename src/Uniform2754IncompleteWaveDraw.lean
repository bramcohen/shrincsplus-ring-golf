import Uniform2754IncompleteWaveCompile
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
abbrev Fits (n : ℕ) := Test → Finset (Fin n) → Prop

def Scheme.draw (fit : Fits n) : Scheme → Finset (Fin n) → (Finset (Fin n) → ℚ≥0) → ℚ≥0
  | .grant, _, k => k ∅
  | .fail, _, _ => 0
  | .test t, A, k => ∑ X ∈ A.powerset, if fit t X then k X else 0
  | .scale c u, A, k => c * u.draw fit A k
  | .add u v, A, k => u.draw fit A k + v.draw fit A k
  | .join u v, A, k => u.draw fit A fun X =>
      (v X.card).draw fit (A \ X) (fun Y => k (X ∪ Y))

theorem Scheme.drawMono (fit : Fits n) (u : Scheme) (A : Finset (Fin n))
    (k q : Finset (Fin n) → ℚ≥0) (le : ∀ X ⊆ A, k X ≤ q X) :
    u.draw fit A k ≤ u.draw fit A q := by
  induction u generalizing A k q with
  | grant => exact le _ (empty_subset _)
  | fail => exact le_rfl
  | test t =>
    rw [draw,draw]
    refine sum_le_sum fun X hX => ?_
    split
    · exact le _ (mem_powerset.mp hX)
    exact le_rfl
  | scale c u ih => exact mul_le_mul' le_rfl (ih A k q le)
  | add u v ih jh => exact add_le_add (ih A k q le) (jh A k q le)
  | join u v ih jh =>
    rw [draw,draw]
    exact ih A _ _ fun X sub => jh _ _ _ _ fun Y hs =>
      le _ (union_subset sub (hs.trans sdiff_subset))

theorem testDraw (fit : Fits n) (t : Test) (A X : Finset (Fin n)) (k : Finset (Fin n) → ℚ≥0)
    (sub : X ⊆ A) (ok : fit t X) :
    k X ≤ (Scheme.test t).draw fit A k := by
  rw [Scheme.draw]
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_powerset.mpr sub))
  rw [if_pos ok]

#print axioms Scheme.drawMono
#print axioms testDraw
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
