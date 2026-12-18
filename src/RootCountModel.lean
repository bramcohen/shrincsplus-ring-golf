import RootCountIndex
import RootCountSingle
import RootFitsModel
import RootFitsLayout
namespace Short2755.Primary.RootGame.CountCert
open Windows Grid.Join.CoverageSplit Finset Distinct FitsCert
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K]
variable (L : Distinct.Layout J K) (r : Row) (hr : r ∈ tightTable)
include hr

theorem byClass (g : ℚ → ℚ) (hp : ∀ v, 0 ≤ v → 0 ≤ g v) (k : K) (t : Fin 3) :
    (Distinct.count L.cls (L.sets k) t:ℚ) *
      single (rate (L.mass k) t) (pay g t) (2^40+r.cap) 0 ≤
    ∑ i ∈ range 28, coeff r g (t.val,i+1) := by
  obtain ⟨hl,hu⟩ := L.weights k
  have hf := payGood g hp t
  have a := singleBound r hr t hl hu (pay g t) hf (by simp [pay])
  have b : (Distinct.count L.cls (L.sets k) t:ℚ) ≤ npos t := by
    exact_mod_cast (L.counts k t).2
  refine (mul_le_mul b a (Distinct.pos (control hl hu t).1 hf _ _) (by positivity)).trans_eq ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : 0 < i+1 ∧ i+1 ≤ 28 := ⟨Nat.succ_pos _,mem_range.mp hi⟩
  simp only [mass,pay,if_pos h,coeff]
  ring

theorem atKey (g : ℚ → ℚ) (hp : ∀ v, 0 ≤ v → 0 ≤ g v) (k : K) :
    Distinct.total (2^40+r.cap) (fun k j => Distinct.rate (L.mass k) (L.cls j))
      (Distinct.masked L.cls L.sets (pay g)) k ≤ RootInactive.both r g := by
  rw [Distinct.group, ←grid]
  exact sum_le_sum fun t _ => byClass L r hr g hp k t

theorem counts : Counts (FitsCert.model L r) r (FitsCert.score L) := by
  intro g h0 hp
  rw [FitsCert.aggregate L r g h0]
  exact (RootGame.mono L.ν (g:=fun _ => RootInactive.both r g)
    (atKey L r hr g hp)).trans_eq (RootGame.const L.ν _)

theorem candidate (ν : RateAudit.Law K) (bad : K → FitsCert.Bad) :
    Counts (FitsCert.model (FitsCert.layout ν bad) r) r (FitsCert.score (FitsCert.layout ν bad)) :=
  counts (FitsCert.layout ν bad) r hr

#print axioms counts
#print axioms candidate
end
end Short2755.Primary.RootGame.CountCert
